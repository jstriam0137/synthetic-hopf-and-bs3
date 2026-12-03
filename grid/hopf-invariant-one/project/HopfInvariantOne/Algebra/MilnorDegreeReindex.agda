{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorDegreeReindex where

-- An equality of internal degrees gives a chain map preserving the
-- actual polynomials. Its homology map therefore computes on cycles.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorInternalGrading as Gr
import HopfInvariantOne.Comparison.Homology as H

module Along (d e : ℕ) (p : d ≡ e) where
  cochain : (n : ℕ) → AbGroupHom (BG.N d n) (BG.N e n)
  cochain n .fst a = a .fst , Gr.At.G.cast n {d = d} {e = e} p (BG.asHomogeneous d n .fst a) .snd
  cochain n .snd = makeIsGroupHom λ _ _ → kerGroup≡ (BG.discard e n) refl
  chain : (n : ℕ) → H.ChainMap (BG.complex d n) (BG.complex e n)
  chain n .H.ChainMap.onIncoming = cochain n
  chain n .H.ChainMap.onMiddle = cochain (suc n)
  chain n .H.ChainMap.onOutgoing = cochain (suc (suc n))
  chain n .H.ChainMap.incoming-square a = kerGroup≡ (BG.discard e (suc n)) refl
  chain n .H.ChainMap.outgoing-square a = kerGroup≡ (BG.discard e (suc (suc n))) refl
  module At (n : ℕ) = H.Induced {source = BG.complex d n} {target = BG.complex e n} (chain n)
    using (onCycles; onHomologyHom; onHomology)
