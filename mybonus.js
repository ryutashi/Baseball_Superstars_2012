/* "나만의 선수 보너스" — applies only to My Player (raise) mode, in the user's own save.
   1. New My Player: each time the player maker (CBBGMakePlayerUI::SetMakePlayer) sets the starting
      abilities for the chosen type, each ability is raised to that type's cap through the game's own
      CBBGPlayerData::SetStatus, which also keeps the game's XOR encoding and checksums consistent.
   2. Premium (cash) items of the My Batter / My Pitcher mode data report as owned
      (CBBGModeData::IsCashItem). The game itself then applies them (Golden Eye, etc.).
   Nothing else is touched: G points, other modes, the payment flow and the game files stay as they are. */
'use strict';

function installMyBonus(vm, opts = {}) {
  const state = { enabled: opts.enabled !== false, applied: 0, cashHits: 0 };
  const S = n => { const a = vm.sym[n]; if (a === undefined) throw new Error('mybonus: missing ' + n); return a; };
  const fMake = S('_ZN16CBBGMakePlayerUI13SetMakePlayerEv');
  const fSetStatus = S('_ZN14CBBGPlayerData9SetStatusE12EnumBodyPartih');
  const fIsCash = S('_ZN12CBBGModeData10IsCashItemEi');
  const fDataMgr = S('_ZN12CGsSingletonI11CBBGDataMgrE10GetInstPtrEv');
  const m8 = vm.m8, r = vm.r;
  const u32 = a => (m8[a] | (m8[a + 1] << 8) | (m8[a + 2] << 16) | (m8[a + 3] << 24)) >>> 0;

  // call the original code of a function that carries an HLE hook
  const callOrig = (addr, args) => {
    const a = addr & ~1;
    vm.hleAt[a >> 1] = 0;
    try { return vm.call(addr, args); } finally { vm.hleAt[a >> 1] = 1; }
  };

  vm.setHLE(fMake & ~1, () => {
    const self = r[0] >>> 0;
    callOrig(fMake, [self]);
    const player = u32(self + 0x84);                 // CBBGMakePlayerUI::m_pPlayer (see SetMakePlayer)
    if (state.enabled && player) {
      for (let part = 0; part < 4; part++) vm.call(fSetStatus, [player, part, 0x7fff, 0]);
      state.applied++;
    }
    r[0] = 0;
  });

  vm.setHLE(fIsCash & ~1, () => {
    const self = r[0] >>> 0, i = r[1] | 0;
    let v = m8[(self + i + 0x1d0) >>> 0] > 0 ? 1 : 0;                  // original: ldrb + cmp #0, gt
    if (!v && state.enabled && i >= 0 && i <= 6) {
      const dm = vm.call(fDataMgr, []) >>> 0;
      if (dm) {
        const bat = u32(dm + 0xb4), pit = u32(dm + 0xb0);
        if ((bat && self === ((bat + 0x3050) >>> 0)) || (pit && self === ((pit + 0x3050) >>> 0))) { v = 1; state.cashHits++; }
      }
    }
    r[0] = v;
  });
  return state;
}
if (typeof module !== 'undefined') module.exports = { installMyBonus };
