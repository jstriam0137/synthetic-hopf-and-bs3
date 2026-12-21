{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiberGap where

-- A low-degree vanishing lemma for a fibration. The possible
-- transgression is ruled out by the cohomology of one fibre.
-- Work before taking components to retain the paths used in descent.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (isConnectedEM; isHomogeneousEM; Iso-EM-ΩEM+1)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)

module With (G : AbGroup ℓ-zero) where
  K = EM G
  o : (n : ℕ) → K n
  o n = 0ₖ n

  Gap : ℕ → Type₀ → Type₀
  Gap n X = (u : X → K n) → T.∥ ((x : X) → u x ≡ o n) ∥₁

  Reduced : ℕ → Pointed₀ → Type₀
  Reduced n X = (x : coHomRed n G X) → x ≡ 0ₕ∙ n

  abstract
    paths : (n : ℕ) (c : K (suc n)) → T.∥ c ≡ o (suc n) ∥₁
    paths n c = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
      (isConnectedSubtr 2 n (subst (λ j → isConnected j (K (suc n)))
        (Cubical.Data.Nat.+-comm 2 n) (isConnectedEM (suc n)))) c (o (suc n))))

  abstract
    reduced : {n : ℕ} (X : Pointed₀) → Gap n (typ X) → Reduced n X
    reduced {n} X gap = S.elim (λ _ → S.isSetPathImplicit) λ u →
      T.rec (S.squash₂ _ _) (λ p → cong S.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM n) (funExt p))) (gap (fst u))

    raw : {n : ℕ} (X : Pointed₀) → Reduced (suc n) X → Gap (suc n) (typ X)
    raw {n} X gap u = T.rec T.squash₁ (λ p → T.map (λ q → funExt⁻ (cong fst q))
      (Iso.fun S.PathIdTrunc₀Iso (gap S.∣ u , p ∣₂))) (paths n (u (pt X)))

    by-map : {A B : Type₀} (n : ℕ) (f : A → B) →
      isConnectedFun (suc n) f → Gap n A → Gap n B
    by-map n f c g u = T.map (Iso.inv (elim.isIsoPrecompose f (suc n)
      (λ b → (u b ≡ o n) , isOfHLevelPath' (suc n) (hLevelEM G n) _ _) c)) (g (u ∘ f))

  module Step {A B : Pointed₀} (f : A →∙ B)
    (n k r : ℕ) (size : 2 + n ≡ k + r)
    (base : isConnected (suc k) (typ B)) (conn : isConnectedFun r (fst f))
    (small : Gap n (fiber (fst f) (pt B))) where
    private
      module Over (u : typ B → K (suc n)) (v : (a : typ A) → u (fst f a) ≡ o (suc n)) where
        P : typ B → Type₀
        P b = u b ≡ o (suc n)
        φ : (b : typ B) → fiber (fst f) b → P b
        φ b (a , p) = subst P p (v a)
        Fill : typ B → Type₀
        Fill b = fiber (λ (w : Unit → P b) (_ : fiber (fst f) b) → w tt) (φ b)
        level : (b : typ B) → isOfHLevel k (Fill b)
        level b = isOfHLevelPrecomposeConnected k r
          (λ (_ : Unit) → P b , subst (λ m → isOfHLevel m (P b)) size
            (isOfHLevelPath' (2 + n) (hLevelEM G (suc n)) _ _))
          (λ _ → tt) (isConnected→isConnectedFun _ (conn b)) (φ b)

        at-base : (c : K (suc n)) → c ≡ o (suc n) →
          (h : fiber (fst f) (pt B) → c ≡ o (suc n)) →
          T.∥ Σ[ t ∈ (c ≡ o (suc n)) ] (λ _ → t) ≡ h ∥₁
        at-base c e = J (λ d _ → (h : fiber (fst f) (pt B) → d ≡ o (suc n)) →
          T.∥ Σ[ t ∈ (d ≡ o (suc n)) ] (λ _ → t) ≡ h ∥₁)
          (λ h → let i = Iso-EM-ΩEM+1 {G = G} n in
            T.map (λ p → Iso.fun i (o n) , funExt λ a →
              cong (Iso.fun i) (sym (p a)) ∙ Iso.sec i (h a)) (small (Iso.inv i ∘ h)))
          (sym e)

        solve : T.∥ ((b : typ B) → P b) ∥₁
        solve = T.rec T.squash₁ (λ p → T.map (λ { (t , q) b →
          fst (Iso.inv (elim.isIsoPrecompose (λ (_ : Unit) → pt B) k
            (λ z → Fill z , level z) (isConnectedPoint k base (pt B)))
            (λ _ → (λ _ → t) , q) b) tt }) (at-base _ p (φ (pt B)))) (paths n _)

    abstract
      ascend : Gap (suc n) (typ A) → Gap (suc n) (typ B)
      ascend g u = T.rec T.squash₁ (Over.solve u) (g (u ∘ fst f))

  -- If the restriction to one fibre vanishes, a class of the total
  -- space comes from the base in this range. There need not be a
  -- preferred representative, or even a preferred class on the base.
  module Descent {A B : Pointed₀} (f : A →∙ B)
    (n k r : ℕ) (size : 2 + n ≡ k + r)
    (base : isConnected (suc k) (typ B)) (conn : isConnectedFun r (fst f))
    (small : Gap n (fiber (fst f) (pt B))) where

    private
      module Over (u : typ A → K n) where
        Fill : typ B → Type₀
        Fill b = fiber (λ (w : Unit → K n) (_ : fiber (fst f) b) → w tt) (u ∘ fst)
        level : (b : typ B) → isOfHLevel k (Fill b)
        level b = isOfHLevelPrecomposeConnected k r
          (λ (_ : Unit) → K n , subst (λ m → isOfHLevel m (K n)) size (hLevelEM G n))
          (λ _ → tt) (isConnected→isConnectedFun _ (conn b)) (u ∘ fst)

        solve : T.∥ Σ[ v ∈ (typ B → K n) ] v ∘ fst f ≡ u ∥₁
        solve = T.map (λ p →
          let s = Iso.inv (elim.isIsoPrecompose (λ (_ : Unit) → pt B) k
                    (λ b → Fill b , level b) (isConnectedPoint k base (pt B)))
                    (λ _ → (λ _ → o n) , funExt λ a → sym (p a))
          in (λ b → fst (s b) tt) , funExt λ a → funExt⁻ (snd (s (fst f a))) (a , refl))
          (small (u ∘ fst))

    abstract
      descend : (u : typ A → K n) → T.∥ Σ[ v ∈ (typ B → K n) ] v ∘ fst f ≡ u ∥₁
      descend = Over.solve
