{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TransferFrame where

-- Map out of three copies of the line by adjoining the last line.
-- The resulting four-line comparison is tested on its bottom sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; assoc)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int using (abs)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereToPropElim)
open import Cubical.HITs.Sn.Degree using (degree)
open import Cubical.HITs.Susp using (Susp; Susp∙; merid; north; suspFun; toSusp; congSuspEquiv)
open import Cubical.HITs.Join using (join; join→; inl)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import StemSeven.JamesJoin using (Suspⁿ; up; chart; natural)
import SyntheticGeometry.BS3.Polar.JoinMaps as J
open import LineRead using (raw)
open import CrossPower using (power; commute)
import FreeTransfer as F
import FreeDesuspension as R
open import PowerAgreement using (Null; change)

module On (C L : Type₀) where
  B = join (Suspⁿ 4 C) L
  D = join (S₊ 9) L
  d = inl {B = L} (ptSn 9)
  U = Suspⁿ 3 C → typ (Ω (S₊∙ 9))
  V = D → typ (Ω (Susp∙ D))

  M : (D → B) → U → V
  M θ f = toSusp (D , d) ∘ join→ (raw (S₊∙ 9) f) (idfun _) ∘ θ

  twice : V → V
  twice f x = f x ∙ f x
  eight = twice ∘ twice ∘ twice

  module At (a : Suspⁿ 3 C ≃ S₊ 8) (l : L ≃ S₊ 1) where
    to : (X : Type₀) → join X L ≃ Suspⁿ 2 X
    to X = compEquiv (J.map-equiv (idEquiv _) l) (chart 1 X)
    right : D ≃ S₊ 11
    right = to (S₊ 9)
    left : B ≃ S₊ 11
    left = compEquiv (to _) (congSuspEquiv (congSuspEquiv (congSuspEquiv a)))

    on : U → F.U
    on f = f ∘ invEq a

    abstract
      square : (f : U) (x : B) →
        fst right (join→ (raw (S₊∙ 9) f) (idfun _) x) ≡ up 2 (F.cone (on f)) (fst left x)
      square f x = let
        g = raw (S₊∙ 9) f
        h = F.cone (on f)
        e = congSuspEquiv a
        p = F.pre (S₊∙ 9) f (invEq a)
        q : g ≡ h ∘ fst e
        q = funExt (λ v → cong g (sym (retEq e v))) ∙ cong (_∘ fst e) (sym p)
        in cong (fst (chart 1 _)) (J.map-compose g (idfun _) (idfun _) (fst l) x
             ∙ sym (J.map-compose (idfun _) (fst l) g (idfun _) x))
          ∙ natural 1 g (join→ (idfun _) (fst l) x)
          ∙ funExt⁻ (cong (up 2) q ∙ F.two h (fst e)) (fst (to _ ) x)

      octuple : {X : Type₀} {x : X} (u : x ≡ x) →
        ((u ∙ u) ∙ (u ∙ u)) ∙ ((u ∙ u) ∙ (u ∙ u)) ≡ power 8 u
      octuple u = let v = u ∙ u ; w = v ∙ v in
        sym (assoc v v w) ∙ sym (assoc u u (v ∙ w)) ∙ cong (u ∙_) (cong (u ∙_)
          (sym (assoc u u w) ∙ cong (u ∙_) (cong (u ∙_)
            (sym (assoc u u v) ∙ cong (u ∙_) (cong (u ∙_) (cong (u ∙_) (rUnit u)))))))

    module Check (θ : D → B) (r : S₊ 11 → D) where
      δ = fst left ∘ θ ∘ r
      post : V → F.V
      post v x = cong (suspFun (fst right)) (v (r x))

      abstract
        check : fst right d ≡ ptSn 11 → (u : U) →
          post (eight (M θ u)) ≡ power 8 ∘ F.test δ (on u)
        check p u = funExt λ x → let v = M θ u (r x) in
          cong (cong (suspFun (fst right))) (octuple v)
          ∙ commute (suspFun (fst right)) 8 v
          ∙ cong (power 8) (cong-∙ (suspFun (fst right)) (merid _) (sym (merid d))
            ∙ cong₂ (λ z w → merid z ∙ sym (merid w)) (square u (θ (r x))) p)

        restore : {W : Type₀} (f : W → U) (k : ℕ) →
          Null (λ w → power (k · 8) ∘ on (f w)) → Null (λ w → power (k · 8) ∘ f w)
        restore f k = T.map (λ { (v , e) → v ∘ fst a , λ w → funExt (λ x →
          cong (power (k · 8) ∘ f w) (sym (retEq a x)) ∙ funExt⁻ (e w) (fst a x)) })

        reflect : {W : Type₀} (dim : R.D 7 W) (w₀ : W) (k : ℕ) → abs (degree 11 δ) ≡ k →
          (f : W → U) → Null (eight ∘ M θ ∘ f) → Null (λ w → power (k · 8) ∘ f w)
        reflect dim w₀ k a₀ f q = T.rec T.squash₁ (λ p → restore f k
          (T.map (λ h → (power (k · 8) ∘ on (f w₀)) , h)
            (F.Family.reflect-degree dim w₀ k 8 δ a₀ (on ∘ f)
            (R.With.push dim w₀ (eight ∘ M θ ∘ f) _ post (check p ∘ f)
              (T.map (λ { (v , e) w → e w ∙ sym (e w₀) }) q)))))
          (sphereToPropElim 10 {A = λ x → T.∥ x ≡ ptSn 11 ∥₁}
            (λ _ → T.squash₁) T.∣ refl ∣₁ (fst right d))
