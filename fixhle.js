/* Game fixes for Baseball Superstars 2012 1.3.2 (behaviour changes, kept apart from the exact speed ports).
   1. Classic pitching: after choosing where to throw, the blue back button at the bottom left (a touch key
      sending CLR = -16) reached CBBGGameRun::CONTROL_HANDLER_COMMON, which turns CLR into '*' in this state
      and opened the pause menu. A CLR that comes from that touch key while the classic pitch UI is choosing
      (its state 1: location chosen, 2: pitch wheel) now goes to CBBGClassicPitchUI::KeyPressed(-16) instead,
      which steps the choice back. The hardware/menu back key (not a touch key) still opens the menu. */
'use strict';
function installFixHLE(vm, opts = {}) {
  const m8 = vm.m8, r = vm.r, S = n => vm.sym[n];
  const u32 = a => (m8[a] | (m8[a + 1] << 8) | (m8[a + 2] << 16) | (m8[a + 3] << 24)) >>> 0;
  const stats = { classicBack: 0 };
  const fTouchKey = S('_ZN11CGsTouchMgr11GetTouchKeyEv'), fKey = S('_ZN11CBBGGameRun10KeyPressedEi');
  const fCRun = S('_ZN18CBBGClassicPitchUI3RunEv'), fCKey = S('_ZN18CBBGClassicPitchUI10KeyPressedEi');
  const fGKey = S('_ZN10CBBGGameUI10KeyPressedEi');
  if (opts.classicBack !== false && fTouchKey && fKey && fCRun && fCKey && (fKey & ~1) === 0x2c0266 && (fTouchKey & ~1) === 0x28f5fa && fGKey) {
    let touchClr = false, ui = 0, gui = 0;
    vm.setHLE(fGKey & ~1, () => { gui = r[0] >>> 0; return vm.FALL; });   // CBBGGameUI (menu flags at 0x14/0x18/0x19)
    vm.setHLE(fTouchKey & ~1, () => { const v = u32(r[0] + 0x2c); touchClr = (v | 0) === -16; r[0] = v; });   // returns this->key
    vm.setHLE(fCRun & ~1, () => { ui = r[0] >>> 0; return vm.FALL; });
    vm.setHLE(fKey & ~1, () => {
      const key = r[1] | 0, fromTouch = touchClr; touchClr = false;
      const menuUp = !gui || m8[gui + 0x14] || m8[gui + 0x15] || m8[gui + 0x18] || m8[gui + 0x19];   // a menu is open: its back button closes it
      if (key === -16 && fromTouch && ui && !menuUp) {
        const st = u32(ui + 0x40);
        if (st === 1 || st === 2) {
          stats.classicBack++;
          vm.call(fCKey, [ui, -16 >>> 0]);
          return;                                   // swallowed: no pause menu
        }
      }
      return vm.FALL;
    });
  }
  return stats;
}
if (typeof module !== 'undefined') module.exports = { installFixHLE };
if (typeof window !== 'undefined') window.installFixHLE = installFixHLE;
