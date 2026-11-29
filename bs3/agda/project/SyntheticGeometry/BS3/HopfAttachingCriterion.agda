{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.HopfAttachingCriterion where

-- The untruncated attaching nullhomotopy detects preservation of the
-- specified multiplication. No associativity of that multiplication is
-- an input to this criterion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.Susp as S
import Cubical.HITs.Pushout as P
import SyntheticGeometry.BS3.HopfJoin as Hopf
import SyntheticGeometry.BS3.HopfPlaneClutching as Clutch
import SyntheticGeometry.BS3.HopfPlaneAssociativity as Plane
import SyntheticGeometry.BS3.LoopMultiplication as LM

module Construction {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB) (e : X ≃∙ Ω B)
  (multiply : typ X → typ X → typ X)
  (left-unit : (x : typ X) → multiply (pt X) x ≡ x)
  (right-unit : (x : typ X) → multiply x (pt X) ≡ x)
  (connected : isConnected 2 (typ X)) where

  module H = Hopf.Construction X multiply left-unit right-unit connected using (Family; left)
  module A = Plane.Construction X multiply left-unit right-unit connected using (Plane)

  classifier : S.Susp (typ X) → typ B
  classifier S.north = pt B
  classifier S.south = pt B
  classifier (S.merid a i) = e .fst .fst a (~ i)

  Product : Type (ℓ-max ℓ ℓB)
  Product = (a x : typ X) → e .fst .fst (multiply a x) ≡ e .fst .fst a ∙ e .fst .fst x
  Null : Type (ℓ-max ℓ ℓB)
  Null = (z : Σ (S.Susp (typ X)) H.Family) → pt B ≡ classifier (fst z)

  module FromNull (null : Null) where
    q : (b : S.Susp (typ X)) → H.Family b → pt B ≡ classifier b
    q b x = null (b , x)
    naturality : {b c : S.Susp (typ X)} (p : b ≡ c) (x : H.Family b)
      → subst (λ b → pt B ≡ classifier b) p (q b x) ≡ q c (subst H.Family p x)
    naturality {b = b} p x = J
      (λ c p → subst (λ b → pt B ≡ classifier b) p (q b x) ≡ q c (subst H.Family p x))
      (transportRefl (q b x) ∙ cong (q b) (sym (transportRefl x))) p

    clutch : (a x : typ X)
      → q S.south (multiply a x) ≡ q S.north x ∙ sym (e .fst .fst a)
    clutch a x = sym (cong (q S.south) (uaβ (H.left a) x))
      ∙ sym (naturality (S.merid a) x)
      ∙ fromPathP (compPath-filler (q S.north x) (sym (e .fst .fst a)))

    south : (a : typ X) → q S.south a ≡ q S.north (pt X) ∙ sym (e .fst .fst a)
    south a = cong (q S.south) (sym (right-unit a)) ∙ clutch a (pt X)
    north : (x : typ X) → q S.south x ≡ q S.north x
    north x = cong (q S.south) (sym (left-unit x)) ∙ clutch (pt X) x
      ∙ cong (λ p → q S.north x ∙ sym p) (e .snd) ∙ sym (rUnit (q S.north x))

    product : Product
    product a x = cong sym
      (isoFunInjective (equivToIso (compPathlEquiv (q S.north (pt X)))) _ _
        (sym (south (multiply a x)) ∙ clutch a x
          ∙ cong (_∙ sym (e .fst .fst a)) (sym (north x) ∙ south x)
          ∙ sym (assoc (q S.north (pt X)) (sym (e .fst .fst x)) (sym (e .fst .fst a))))
        ∙ sym (symDistr (e .fst .fst a) (e .fst .fst x)))

  from-product : Product → Null
  from-product product (b , x) = subst (λ z → pt B ≡ z) (agreement b) (C.read b x)
    where
    module C = Clutch.Construction X B e multiply left-unit right-unit connected product
      using (classifier; read)
    agreement : (b : S.Susp (typ X)) → C.classifier b ≡ classifier b
    agreement S.north = refl
    agreement S.south = refl
    agreement (S.merid a i) = refl

  agrees-from-null : Null → (a x : typ X) → multiply a x ≡ LM.multiply B X e a x
  agrees-from-null null a x = isoFunInjective (equivToIso (e .fst)) _ _
    (FromNull.product null a x ∙ sym (LM.preserves B X e a x))

  PlaneExtension : Type (ℓ-max ℓ ℓB)
  PlaneExtension = Σ[ k ∈ (A.Plane → typ B) ] ((b : S.Susp (typ X)) → k (P.inr b) ≡ classifier b)

  from-extension : PlaneExtension → Product
  from-extension (k , over) = FromNull.product λ { (b , x) →
    sym (over S.north) ∙ sym (cong k (P.push (S.north , pt X)))
      ∙ cong k (P.push (b , x)) ∙ over b }

  extension-from-product : Product → PlaneExtension
  extension-from-product product = extend , λ _ → refl
    where
    extend : A.Plane → typ B
    extend (P.inl tt) = pt B
    extend (P.inr b) = classifier b
    extend (P.push z i) = from-product product z i
