{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives where

-- Explicit representatives and the specified scalar basis in every
-- degree of RP∞, the input to the projective product coefficient maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupEquiv; compGroupEquiv)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Raw
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as P
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as Ring

rep : (q : ℕ) → P.X → EM ℤ/2 q
rep zero y = fone
rep (suc q) y = subst (EM ℤ/2) (Ring.+'-suc₁ q) (Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = 1} {m = q} y (rep q y))

private
  change : {n m : ℕ} (e : n ≡ m) (b : P.X → EM ℤ/2 n) →
    ST.∣ (λ y → subst (EM ℤ/2) e (b y)) ∣₂ ≡ subst (λ h → coHom h ℤ/2 P.X) e ST.∣ b ∣₂
  change {n} = J (λ m e → (b : P.X → EM ℤ/2 n) → ST.∣ (λ y → subst (EM ℤ/2) e (b y)) ∣₂ ≡ subst (λ h → coHom h ℤ/2 P.X) e ST.∣ b ∣₂)
    (λ b → cong ST.∣_∣₂ (funExt λ y → transportRefl (b y)) ∙ sym (transportRefl ST.∣ b ∣₂))

represents : (q : ℕ) → ST.∣ rep q ∣₂ ≡ P.gen q
represents zero = refl
represents (suc q) = change (Ring.+'-suc₁ q) _
  ∙ cong (λ h → subst (λ k → coHom k ℤ/2 P.X) (Ring.+'-suc₁ q)
       (Cup._⌣_ {G'' = ℤ/2Ring} {n = 1} {m = q} ST.∣ (λ x → x) ∣₂ h)) (represents q)

coordinate : (q : ℕ) → coHom q ℤ/2 P.X ≃ Bool
coordinate q = compGroupEquiv (GroupIso→GroupEquiv (Ring.HⁿRP∞≅ℤ/2 q)) Bits.binary .fst

reads : (q : ℕ) (b : Bool) → coordinate q .fst (P.bit q b) ≡ b
reads q false = IsGroupHom.pres1 (compGroupEquiv (GroupIso→GroupEquiv (Ring.HⁿRP∞≅ℤ/2 q)) Bits.binary .snd)
reads q true = cong (Bits.binary .fst .fst) (cong (Iso.fun (Ring.HⁿRP∞≅ℤ/2 q .fst)) (sym (Ring.eRP∞^-isGen q))
  ∙ Iso.sec (Ring.HⁿRP∞≅ℤ/2 q .fst) fone)

basis : (q : ℕ) → isEquiv (P.bit q)
basis q = subst isEquiv (funExt λ b → cong (invEq (coordinate q)) (sym (reads q b)) ∙ retEq (coordinate q) (P.bit q b))
  (invEquiv (coordinate q) .snd)
