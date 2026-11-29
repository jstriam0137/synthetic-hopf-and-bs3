{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TransverseHemisphere where

-- Read the specified selected carrier sweep at its original marked
-- poles, implementing the documented selected/sweep.patch variant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets; plane-family)
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as R
import SyntheticGeometry.BS3.Selected.EquivalencePathReadback as PathReading
import SyntheticGeometry.BS3.Selected.ProjectivePoles as Poles

module Construction (T : TwoPointSets) where
  module E = R.Construction T using (flip; Xhalf; Xsweep; module A; module N)
  via : (i j : T .fst) → E.Xhalf (J.inl i) ≡ J.inl i
  via i j = J.push (E.flip i) (J.inl j) ∙ sym (J.push i (J.inl j))

  private
    back : plane-family T → J.join (J.join (T .fst) (T .fst)) (T .fst)
    back = invEq J.joinAssocDirect
    equivalence : J.join (J.join (T .fst) (T .fst)) (T .fst) ≃ plane-family T
    equivalence = J.joinAssocDirect
    back-via : (i j : T .fst) → cong back (via i j)
      ≡ cong J.inl (J.push (E.flip i) j ∙ sym (J.push i j))
    back-via i j = congFunct back (J.push (E.flip i) (J.inl j)) (sym (J.push i (J.inl j)))
      ∙ sym (congFunct J.inl (J.push (E.flip i) j) (sym (J.push i j)))

  selected-pole : (i : T .fst) → E.Xsweep (J.inl i) ≡ via i i
  selected-pole i = Poles.Motion.left (T .fst) E.flip (E.A.sweep false) (T .fst) i i refl

  axis : T .fst → plane-family T
  axis w = J.inr (J.inr w)
  stationary : (w : T .fst) → E.Xsweep (axis w) ≡ refl
  stationary = Poles.Motion.axis (T .fst) E.flip (E.A.sweep false) (T .fst)

  Disk = J.join (T .fst) (J.join (T .fst) Unit)
  tip : Disk
  tip = J.inr (J.inr tt)
  embed : T .fst → Disk → plane-family T
  embed w = J.join→ (λ x → x) (J.join→ (λ x → x) (λ _ → w))
  half : Disk → Disk
  half = J.join→ E.flip (J.join→ E.flip (λ x → x))
  disk-contractible : isContr Disk
  disk-contractible = J.isContrJoinR (J.isContrJoinR isContrUnit)
  inside : (x : Disk) → half x ≡ x
  inside x = isContr→isProp disk-contractible (half x) x
  half-embed : (w : T .fst) (x : Disk) → E.Xhalf (embed w x) ≡ embed w (half x)
  half-embed w (J.inl b) = refl
  half-embed w (J.inr (J.inl b)) = refl
  half-embed w (J.inr (J.inr tt)) = refl
  half-embed w (J.inr (J.push b tt i)) = refl
  half-embed w (J.push b (J.inl c) i) = refl
  half-embed w (J.push b (J.inr tt) i) = refl
  half-embed w (J.push b (J.push c tt j) i) = refl

  preserves : (w : T .fst) (x : Disk)
    → E.Xsweep (embed w x) ≡ half-embed w x ∙ cong (embed w) (inside x)
  preserves w x = subst
    (λ z → E.Xsweep (embed w z) ≡ half-embed w z ∙ cong (embed w) (inside z))
    (disk-contractible .snd x) at-tip
    where
    inside-tip : inside tip ≡ refl
    inside-tip = isProp→isSet (isContr→isProp disk-contractible) tip tip (inside tip) refl
    at-tip : E.Xsweep (embed w tip) ≡ half-embed w tip ∙ cong (embed w) (inside tip)
    at-tip = stationary w ∙ sym
      (cong (λ p → refl ∙ cong (embed w) p) inside-tip ∙ sym (lUnit refl))
