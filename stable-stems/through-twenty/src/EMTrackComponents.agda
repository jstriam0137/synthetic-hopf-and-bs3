{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackComponents where

-- Reduced cohomology classifies differences of unpointed homotopies
-- into EM(G,n+1), n positive. Zero difference detects equality of
-- components. Vanishing of Hⁿ therefore selects a component from
-- mere existence, including when neither endpoint is constant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; +-comm)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr; isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (isConnectedEM; ΩEM+1→EM→ΩEM+1-gen; EM→ΩEM+1-gen)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂; ∥_∥₂; squash₂)
import EMTrackClass

module At (G : AbGroup ℓ-zero) (k : ℕ) (X : Pointed₀) where
  module D = EMTrackClass.At G k
  open D using (n; A; B; δ)
  open D.On X

  private
    abstract
      cancel : {x y : B} (p q : x ≡ y) → δ p q ≡ 0ₖ n → p ≡ q
      cancel {x} p = J (λ y r → (q : x ≡ y) → δ r q ≡ 0ₖ n → r ≡ q)
        (λ q d → lUnit refl ∙ sym (ΩEM+1→EM→ΩEM+1-gen n x (refl ∙ refl))
          ∙ cong (EM→ΩEM+1-gen n x) (D.same refl ∙ sym d)
          ∙ ΩEM+1→EM→ΩEM+1-gen n x (refl ∙ q) ∙ sym (lUnit q)) p

  abstract
    detects : (u : typ X → A) → D.class X u ≡ 0ₕ∙ n → T.∥ u ≡ (λ _ → 0ₖ n) ∥₁
    detects u e = T.rec T.squash₁ (λ (s : u (pt X) ≡ 0ₖ n) →
      T.map (cong fst) (Iso.fun ST.PathIdTrunc₀Iso (sym (D.pointed X (u , s)) ∙ e)))
      (inhabited (isConnectedPath 1 (isConnectedSubtr 2 k
        (subst (λ j → isConnected j A) (+-comm 2 k) (isConnectedEM {G' = G} n)))
        (u (pt X)) (0ₖ n)))

    complete : {f g : typ X → B} (p q : Track f g) →
      difference p q ≡ 0ₕ∙ n → T.∥ p ≡ q ∥₁
    complete p q e = T.map (λ h → funExt λ x → cancel (p x) (q x) (funExt⁻ h x))
      (detects (λ x → δ (p x) (q x)) e)

  module Gap (zero : (z : fst (D.H X)) → z ≡ 0ₕ∙ n) {f g : typ X → B}
             (exists : T.∥ Track f g ∥₁) where
    abstract
      unique : (p q : Track f g) → ∣ p ∣₂ ≡ ∣ q ∣₂
      unique p q = Iso.inv ST.PathIdTrunc₀Iso (complete p q (zero _))

    chosen : ∥ Track f g ∥₂
    chosen = T.rec→Set squash₂ ∣_∣₂ unique exists

    abstract
      agrees : (p : Track f g) → chosen ≡ ∣ p ∣₂
      agrees p = cong (T.rec→Set squash₂ ∣_∣₂ unique) (T.squash₁ exists T.∣ p ∣₁)
