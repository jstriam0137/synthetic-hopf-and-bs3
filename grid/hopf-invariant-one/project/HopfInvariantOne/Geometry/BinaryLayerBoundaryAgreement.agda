{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BinaryLayerBoundaryAgreement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
import HopfInvariantOne.Geometry.HomotopyLES as LES
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as Shift

private
  bits : (a b : Bool) → (a ≡ false → b ≡ false) → (b ≡ false → a ≡ false) → a ≡ b
  bits false false f g = refl
  bits false true f g = Empty.rec (true≢false (f refl))
  bits true false f g = Empty.rec (true≢false (g refl))
  bits true true f g = refl

module At {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) where
  private module F = LES.FiberLES f using (F; boundary; image-forward; kernel-boundary)
  private module S = Shift.Sequence f n using (boundary; kernel-boundary; boundary-forward-zero)
  G = LES.πAb n F.F
  module Read (r : AbGroupHom G ℤ/2) (faithful : ∀ x y → r .fst x ≡ r .fst y → x ≡ y) where
    private
      module V = AbGroupStr (G .snd)
      bit = compGroupHom r (GroupEquiv→GroupHom Bits.binary)
      inject : ∀ x y → bit .fst x ≡ bit .fst y → x ≡ y
      inject x y eq = faithful x y (isoFunInjective (equivToIso (Bits.binary .fst)) _ _ eq)
      raw-zero : (z : G .fst) → bit .fst z ≡ false → z ≡ V.0g
      raw-zero z p = inject z V.0g (p ∙ sym (IsGroupHom.pres1 (bit .snd)))
      bit-zero : (z : G .fst) → z ≡ V.0g → bit .fst z ≡ false
      bit-zero z p = cong (bit .fst) p ∙ IsGroupHom.pres1 (bit .snd)
      to-shifted : ∀ x → isInKer (F.boundary n) x → isInKer S.boundary x
      to-shifted x ker = PT.rec (V.is-set _ _) (λ { (a , p) → cong (S.boundary .fst) (sym p) ∙ S.boundary-forward-zero a }) (F.kernel-boundary n x ker)
    point : (x : LES.πAb (suc n) Y .fst) → F.boundary n .fst x ≡ S.boundary .fst x
    point x = inject a b (bits (bit .fst a) (bit .fst b)
      (λ p → bit-zero b (to-shifted x (raw-zero a p)))
      (λ p → bit-zero a (F.image-forward n x (S.kernel-boundary x (raw-zero b p)))))
      where
      a = F.boundary n .fst x
      b = S.boundary .fst x
    agrees : F.boundary n ≡ S.boundary
    agrees = GroupHom≡ (funExt point)

module Identity (X : Pointed₀) (n : ℕ) where
  open import HopfInvariantOne.Geometry.EMHomotopyEvaluation using (πAbMap-identity)
  private module F = LES.FiberLES (idfun∙ X) using (boundary; image-forward)
  private module S = Shift.Sequence (idfun∙ X) n using (boundary; boundary-forward-zero)
  point : (x : LES.πAb (suc n) X .fst) → F.boundary n .fst x ≡ S.boundary .fst x
  point x = F.image-forward n x PT.∣ x , p ∣₁ ∙ sym (cong (S.boundary .fst) (sym p) ∙ S.boundary-forward-zero x)
    where
    p = cong (λ u → u .fst x) (πAbMap-identity (suc n) X)
