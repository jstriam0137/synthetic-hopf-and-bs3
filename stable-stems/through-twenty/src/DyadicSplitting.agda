{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DyadicSplitting where

-- Split the primary subgroup when the image of 2^r has a unique
-- halving operation. Finite generation is one way to prove uniqueness.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop; ΣPathP)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; GroupEquiv; IsGroupHom; isInjective; isSurjective; isInIm; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; BijectionIsoToGroupEquiv; isPropIsInKer)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; imGroup)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import GeneratedFrames using (Generated)
open import DyadicPowers using (module At; natural)
import FiniteDivision
open IsGroupHom

module For (V : AbGroup ℓ-zero) (r : ℕ) where
  private
    module A = AbGroupStr (snd V)
    module F = FiniteDivision.For V (pos 2)
  open At V

  K = kerGroup (mul r)
  L = imGroup (mul r)
  G = AbGroup→Group V

  add : GroupHom (DirProd K L) G
  fst add (x , y) = fst x A.+ fst y
  snd add = makeIsGroupHom λ _ _ → AbGroupTheory.comm-4 V _ _ _ _

  Halves : Type
  Halves = (x : fst V) → T.∥ Σ[ y ∈ fst V ] D (suc r) y ≡ D r x ∥₁

  Cancels : Type
  Cancels = (x : fst V) → isInIm (mul r) x → D 1 x ≡ A.0g → x ≡ A.0g

  module Division (divide : Halves) where
    preimage : (k : ℕ) (x : fst V) → isInIm (mul r) x →
      T.∥ Σ[ y ∈ fst L ] D k (fst y) ≡ x ∥₁
    preimage zero x im = T.∣ (x , im) , refl ∣₁
    preimage (suc k) x im = T.rec T.squash₁ (λ { (y , p) →
      T.rec T.squash₁ (λ { (z , q) → T.map
        (λ { (w , t) → w , cong (D 1) t ∙ q ∙ p })
        (preimage k (D r z) T.∣ z , refl ∣₁) }) (divide y) }) im

  module Split (divide : Halves) (cancel : Cancels) where
    private
      open Division divide

      forward : (k : ℕ) (x : fst V) → isInIm (mul r) x → isInIm (mul r) (D k x)
      forward k x = T.map (λ { (y , q) → D k y , natural (mul r) k y ∙ cong (D k) q })

    abstract
      no-torsion : (k : ℕ) (x : fst V) → isInIm (mul r) x → D k x ≡ A.0g → x ≡ A.0g
      no-torsion zero x im p = p
      no-torsion (suc k) x im p = no-torsion k x im (cancel (D k x) (forward k x im) p)

      torsion : (k : ℕ) (x : fst V) → D k x ≡ A.0g → D r x ≡ A.0g
      torsion k x p = no-torsion k (D r x) T.∣ x , refl ∣₁
        (sym (natural (mul r) k x) ∙ cong (D r) p ∙ pres1 (snd (mul r)))

    private
      inject : isInjective add
      inject (x , y) p = ΣPathP (Σ≡Prop (isPropIsInKer (mul r)) first ,
        Σ≡Prop (λ _ → T.squash₁) second)
        where
        second : fst y ≡ A.0g
        second = no-torsion r (fst y) (snd y) (sym (A.+IdL _)
          ∙ cong (A._+ D r (fst y)) (sym (snd x))
          ∙ sym (pres· (snd (mul r)) _ _) ∙ cong (D r) p ∙ pres1 (snd (mul r)))
        first : fst x ≡ A.0g
        first = sym (A.+IdR _) ∙ cong (fst x A.+_) (sym second) ∙ p

      onto : isSurjective add
      onto x = T.map assemble (preimage r (D r x) T.∣ x , refl ∣₁)
        where
        assemble : (Σ[ y ∈ fst L ] D r (fst y) ≡ D r x) →
          Σ[ p ∈ fst (DirProd K L) ] fst add p ≡ x
        assemble (y , q) = ((x A.- fst y , eq) , y) ,
          sym (A.+Assoc _ _ _) ∙ cong (x A.+_) (A.+InvL _) ∙ A.+IdR x
          where
          eq : D r (x A.- fst y) ≡ A.0g
          eq = pres· (snd (mul r)) _ _ ∙ cong (D r x A.+_)
            (presinv (snd (mul r)) _ ∙ cong A.-_ q) ∙ A.+InvR _

    splitting : GroupEquiv (DirProd K L) G
    splitting = BijectionIsoToGroupEquiv (bijIso add inject onto)

    twice : GroupEquiv L L
    twice = BijectionIsoToGroupEquiv (bijIso h
      (λ x p → Σ≡Prop (λ _ → T.squash₁) (cancel (fst x) (snd x) (cong fst p)))
      (λ x → T.map (λ { (y , q) → y , Σ≡Prop (λ _ → T.squash₁) q })
        (preimage 1 (fst x) (snd x))))
      where
      h : GroupHom L L
      fst h x = D 1 (fst x) , forward 1 (fst x) (snd x)
      snd h = makeIsGroupHom (λ x y → Σ≡Prop (λ _ → T.squash₁) (pres· (snd (mul 1)) (fst x) (fst y)))

  abstract
    finite-cancel : Generated V → Halves → Cancels
    finite-cancel gen divide x im p = T.rec (A.is-set _ _) (λ { (h , e) →
        T.rec (A.is-set _ _) (λ { (y , q) → sym q ∙ sym (e y) ∙ cong (fst h (D r y) A.+_) (A.+IdR _)
          ∙ sym (pres· (snd h) _ _) ∙ cong (fst h) (cong (D 1) q ∙ p) ∙ pres1 (snd h) }) im })
          (F.finite (mul r) gen cover)
      where
      cover : F.Covers (mul r)
      cover x = T.map (λ { (y , p) → y , cong (D r y A.+_) (A.+IdR _) ∙ p }) (divide x)

  module From (gen : Generated V) (divide : Halves) where
    open Split divide (finite-cancel gen divide) public
