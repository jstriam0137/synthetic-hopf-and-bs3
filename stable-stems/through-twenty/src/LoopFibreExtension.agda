{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopFibreExtension where

-- The obstruction to extending F → Z across the base ΩS^(e+2)
-- can be checked on the letter sphere S^d. Only the connectivity
-- of the two comparison maps enters the argument.
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels hiding (extend)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Transport using (subst⁻; substSubst⁻)
open import Cubical.Data.Unit using (Unit)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; toSusp; toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere; inhabited)
open import StemSeven.JamesDimension using (section-connectivity)

module On (d e k : ℕ) {U Z : Type₀} (h : U → typ (Ω (Susp∙ (Susp (S₊ e)))))
  (j : S₊ d → fiber h refl) (cj : isConnectedFun k j)
  (cσ : isConnectedFun (suc k + e) (toSusp (Susp∙ (S₊ e))))
  (cZ : isConnected ((2 + e) + d) Z) (low : isConnected (3 + d) Z)
  (hZ : isOfHLevel (suc k + e) Z) where
  private
    F = fiber h refl
    V = typ (Ω (Susp∙ (Susp (S₊ e))))
    M : V → Type₀
    M v = fiber h v → Z
    x₀ = ptSn e

    module At (t : S₊ e → F → Z) where
      E : F → Type₀
      E z = fiber (λ (a : S₊ e → Z) (_ : Unit) → a x₀) (λ _ → t x₀ z)
      a b : (z : F) → E z
      a z = (λ x → t x z) , refl
      b z = (λ _ → t x₀ z) , refl

      level : (z : F) → isOfHLevel (suc k) (E z)
      level z = isOfHLevelPrecomposeConnected (suc k) e (λ _ → Z , hZ) (λ _ → x₀)
        (isConnectedPoint e (sphereConnected e) x₀) _

      restricted : T.∥ ((z : S₊ d) → a (j z) ≡ b (j z)) ∥₁
      restricted = T.rec T.squash₁ (λ p → T.map
        (λ q z i → (λ x → p i x z) , λ r _ → q z i r)
        (sphere d (λ z → PathP (λ i → p i x₀ z ≡ t x₀ (j z)) refl refl)
          (λ z → isConnectedPathP (suc d) {A = λ i → p i x₀ z ≡ t x₀ (j z)}
              (isConnectedPath (2 + d) low _ _) _ _)))
        (inhabited (isConnectedPath 1 (section-connectivity e (sphere e) 2 _
          (λ x → section-connectivity d (sphere d) (2 + e) _ (λ _ → cZ)))
          (λ x z → t x (j z)) (λ x z → t x₀ (j z))))

      abstract
        flat : T.∥ ((x : S₊ e) → t x ≡ t x₀) ∥₁
        flat = T.map (λ q x → funExt λ z → cong (λ u → fst u x)
          (Iso.inv (elim.isIsoPrecompose j k
          (λ z → (a z ≡ b z) , isOfHLevelPath' k (level z) _ _)
          cj) q z)) restricted

    σ = toSusp (Susp∙ (S₊ e))
    at-base = snd (toSuspPointed (Susp∙ (S₊ e)))
    N = M ∘ σ

    quiet : (v : V) → v ≡ refl → (t : S₊ e → M v) → T.∥ ((x : S₊ e) → t x ≡ t x₀) ∥₁
    quiet v p = subst (λ w → (t : S₊ e → M w) → T.∥ ((x : S₊ e) → t x ≡ t x₀) ∥₁)
      (sym p) At.flat
    module Sphere (v : N north) where
      edge : S₊ e → N south
      edge x = subst N (merid x) v
      l = merid x₀
      compare = subst⁻ N l ∘ edge
      Fill = (x : S₊ e) → PathP (λ i → N (merid x i)) v (edge x₀)
      along : T.∥ Fill ∥₁
      along = T.map (λ p x → toPathP
        (sym (substSubst⁻ N l (edge x)) ∙ cong (subst N l) (p x) ∙ substSubst⁻ N l (edge x₀)))
        (quiet _ at-base compare)

      out : Fill → (x : Susp (S₊ e)) → N x
      out f north = v
      out f south = edge x₀
      out f (merid x i) = f x i

  abstract
    extend : (v : F → Z) → T.∥ Σ[ s ∈ (U → Z) ] ((u : F) → s (fst u) ≡ v u) ∥₁
    extend v = T.map make (Sphere.along v′)
      where
      v′ : N north
      v′ = subst⁻ M at-base v
      restrict : Iso ((z : V) → M z) ((x : Susp (S₊ e)) → N x)
      restrict = elim.isIsoPrecompose σ (suc k + e)
        (λ z → M z , isOfHLevelΠ (suc k + e) (λ _ → hZ))
        cσ
      make : Sphere.Fill v′ → Σ[ s ∈ (U → Z) ] ((u : F) → s (fst u) ≡ v u)
      make f = (λ x → r (h x) (x , refl)) , λ u →
          (λ i → r (snd u i) (fst u , λ k → snd u (i ∧ k)))
          ∙ cong (λ g → g u) (sym (fromPathP (cong r at-base))
            ∙ cong (subst M at-base) (cong (λ s → s north) (Iso.sec restrict (Sphere.out v′ f)))
            ∙ substSubst⁻ M at-base v)
        where
        r : (z : V) → M z
        r = Iso.inv restrict (Sphere.out v′ f)
