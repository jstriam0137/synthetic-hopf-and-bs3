{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.ProjectedProduct where

-- Native CDProjectedProduct: ordinary projected maps suffice.  The
-- two-connected quaternionic parameter extends the truncated endpoint
-- motion, retaining its calibration at the unit.  No row nullhomotopy
-- or multiplication on the projective target is supplied separately.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
import Cubical.HITs.Truncation as Tr
import SyntheticGeometry.BS3.Selected.HopfStage as Stage

private
  variable ℓ ℓR ℓB : Level

extend : (F : S₊ 3 → Type ℓ) → ((a : S₊ 3) → isOfHLevel 3 (F a))
  → F (ptSn 3) → (a : S₊ 3) → F a
extend F level seed a = Tr.rec (level a) (λ p → subst F p seed)
  (isConnectedPath 3 (sphereConnected 3) (ptSn 3) a .fst)

extend-at-point : (F : S₊ 3 → Type ℓ) (level : (a : S₊ 3) → isOfHLevel 3 (F a))
  (seed : F (ptSn 3)) → extend F level seed (ptSn 3) ≡ seed
extend-at-point F level seed = cong (Tr.rec (level (ptSn 3)) (λ p → subst F p seed))
    (isConnectedPath 3 (sphereConnected 3) (ptSn 3) (ptSn 3) .snd Tr.∣ refl ∣)
  ∙ transportRefl seed

private
  cancel-endpoint : {X : Type ℓ} {b z w : X} (p q : b ≡ z) (r : z ≡ w)
    → (p ∙ r) ∙ sym (q ∙ r) ≡ p ∙ sym q
  cancel-endpoint {b = b} p q = J
    (λ w r → (p ∙ r) ∙ sym (q ∙ r) ≡ p ∙ sym q)
    (cong₂ (λ u v → u ∙ sym v) (sym (rUnit p)) (sym (rUnit q)))

  cancel-common : {X : Type ℓ} {b z w u : X}
    (p : b ≡ z) (s : z ≡ w) (v : w ≡ u) (d : u ≡ b) (r : b ≡ w)
    → (p ∙ s) ∙ sym r ≡ ((p ∙ (s ∙ v)) ∙ d) ∙ sym ((r ∙ v) ∙ d)
  cancel-common p s v d r = sym
    (cong (λ q → (q ∙ d) ∙ sym ((r ∙ v) ∙ d)) (assoc p s v)
      ∙ cancel-endpoint ((p ∙ s) ∙ v) (r ∙ v) d
      ∙ cancel-endpoint (p ∙ s) r v)

module Descent {R : Type ℓR} (B : Pointed ℓB)
  (t : Tr.∥ R ∥ 4 → typ B) (q : S₊ 3 → R) (k : Tr.∥ R ∥ 4)
  (v : (x : S₊ 3) → Tr.∣ q x ∣ ≡ k) (end : t k ≡ pt B)
  (r : (y : R) → pt B ≡ t Tr.∣ y ∣) (e : S₊∙ 3 ≃∙ Ω B)
  (calibration : (x : S₊ 3) → (r (q x) ∙ cong t (v x)) ∙ end ≡ e .fst .fst x)
  (L : S₊ 3 → R → R)
  (at-projection : (a x : S₊ 3) → L a (q x) ≡ q (Stage.sphere3-multiply a x)) where

  unit = ptSn 3
  move : (a : S₊ 3) (y : R) → Tr.∣ L a y ∣ ≡ Tr.∣ L unit y ∣
  move a y = extend (λ b → Tr.∣ L b y ∣ ≡ Tr.∣ L unit y ∣)
    (λ _ → Tr.isOfHLevelTrunc 4 _ _) refl a
  move-at-unit : (y : R) → move unit y ≡ refl
  move-at-unit y = extend-at-point (λ b → Tr.∣ L b y ∣ ≡ Tr.∣ L unit y ∣)
    (λ _ → Tr.isOfHLevelTrunc 4 _ _) refl

  endpoint : (a x : S₊ 3) → Tr.∣ L a (q x) ∣ ≡ k
  endpoint a x = cong (Tr.∣_∣ₕ {n = 4}) (at-projection a x) ∙ v (Stage.sphere3-multiply a x)

  compare-endpoints : (a x : S₊ 3) → move a (q x) ∙ endpoint unit x ≡ endpoint a x
  compare-endpoints a x = extend
    (λ b → move b (q x) ∙ endpoint unit x ≡ endpoint b x)
    (λ _ → isOfHLevelSuc 2 (Tr.isOfHLevelTrunc 4 _ _ _ _))
    (cong (_∙ endpoint unit x) (move-at-unit (q x)) ∙ sym (lUnit (endpoint unit x))) a

  follow : (y z : R) (p : y ≡ z) (c : Tr.∣ z ∣ ≡ k)
    → r y ∙ cong t (cong (Tr.∣_∣ₕ {n = 4}) p ∙ c) ≡ r z ∙ cong t c
  follow y z p = J
    (λ z p → (c : Tr.∣ z ∣ ≡ k)
      → r y ∙ cong t (cong (Tr.∣_∣ₕ {n = 4}) p ∙ c) ≡ r z ∙ cong t c)
    (λ c → cong (λ u → r y ∙ cong t u) (sym (lUnit c))) p

  read-endpoint : (a x : S₊ 3)
    → (r (L a (q x)) ∙ cong t (endpoint a x)) ∙ end
      ≡ e .fst .fst (Stage.sphere3-multiply a x)
  read-endpoint a x = cong (_∙ end)
      (follow (L a (q x)) (q (Stage.sphere3-multiply a x))
        (at-projection a x) (v (Stage.sphere3-multiply a x)))
    ∙ calibration (Stage.sphere3-multiply a x)

  factor : S₊ 3 → R → typ (Ω B)
  factor a y = (r (L a y) ∙ cong t (move a y)) ∙ sym (r (L unit y))

  factor-beta : (a x : S₊ 3)
    → factor a (q x) ≡ e .fst .fst (Stage.sphere3-multiply a x) ∙ sym (e .fst .fst x)
  factor-beta a x = cancel-common (r (L a (q x))) (cong t (move a (q x)))
      (cong t (endpoint unit x)) end (r (L unit (q x)))
    ∙ cong₂ (λ p q → p ∙ sym q)
        (cong (λ w → (r (L a (q x)) ∙ w) ∙ end)
          (sym (congFunct t (move a (q x)) (endpoint unit x))
            ∙ cong (cong t) (compare-endpoints a x))
          ∙ read-endpoint a x)
        (read-endpoint unit x ∙ cong (e .fst .fst) (Stage.sphere3-unit-left x))

  agreement : ((f : R → typ (Ω B)) (x : S₊ 3) → f (q x) ≡ f (q unit))
    → (a x : S₊ 3)
    → e .fst .fst (Stage.sphere3-multiply a x) ≡ e .fst .fst a ∙ e .fst .fst x
  agreement kill a x = isoFunInjective (equivToIso (compPathrEquiv (sym (e .fst .fst x)))) _ _
    (sym (factor-beta a x) ∙ kill (factor a) x ∙ factor-beta a unit
      ∙ cong₂ (λ p q → p ∙ sym q)
          (cong (e .fst .fst) (Stage.sphere3-unit-right a)) (e .snd)
      ∙ sym (rUnit (e .fst .fst a))
      ∙ sym (sym (assoc (e .fst .fst a) (e .fst .fst x) (sym (e .fst .fst x)))
        ∙ cong (e .fst .fst a ∙_) (rCancel (e .fst .fst x))
        ∙ sym (rUnit (e .fst .fst a))))
