{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PostNull where

-- Components of nullhomotopies under postcomposition. The changes
-- invisible to f are exactly the kernel of f on the next homotopy group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; assoc; lUnit; rUnit; lCancel)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'Gr)
open import Cubical.Algebra.Group.Morphisms using (isInKer; isSurjective)
open import HigherStems.TodaNullVariation using (module Adjunct; module Post)

module On {n : ℕ} {Y Z : Pointed₀} (f : Y →∙ Z) (u : S₊∙ (suc n) →∙ Y) where
  private
    X = S₊∙ (suc n)
    module A = Adjunct X Y
    module B = Adjunct X Z
    module V = Post X f
    h = π'∘∙Hom (suc n) f
    t = snd (post∘∙ X f)
    PathToZero = f ∘∙ u ≡ const∙ _ _

  Null = u ≡ const∙ _ _
  Loop = const∙ X Y ≡ const∙ X Y
  Target = ∥ PathToZero ∥₂

  private
    post : Null → PathToZero
    post p = cong (f ∘∙_) p ∙ t

  send : Null → Target
  send p = ∣ post p ∣₂

  private
    abstract
      append : (p : Null) (r : Loop) → post (p ∙ r) ≡ post p ∙ V.loop r
      append p r = cong (_∙ t) (cong-∙ (f ∘∙_) p r)
        ∙ sym (assoc _ _ t)
        ∙ cong (cong (f ∘∙_) p ∙_) (sym (compPathl-cancel t (cong (f ∘∙_) r ∙ t)))
        ∙ assoc (cong (f ∘∙_) p) t (V.loop r)

      cancel : (p : Null) (r : Loop) → post (p ∙ sym r) ∙ V.loop r ≡ post p
      cancel p r = sym (append (p ∙ sym r) r) ∙ cong post (compPathr-cancel r p)

      reflect : (p : Null) (r : Loop) → post (p ∙ sym r) ≡ post p → V.loop r ≡ refl
      reflect p r e = sym (compPathl-cancel (sym (post p)) (V.loop r))
        ∙ cong (sym (post p) ∙_) (cong (_∙ V.loop r) (sym e) ∙ cancel p r) ∙ lCancel _

  abstract
    preserves : (p : Null) (r : Loop) →
      (send (p ∙ sym r) ≡ send p) ≡ isInKer h ∣ A.map r ∣₂
    preserves p r = hPropExt (ST.squash₂ _ _) (ST.squash₂ _ _)
      (λ e → T.rec (ST.squash₂ _ _)
        (λ q → cong ∣_∣₂ (V.natural r ∙ cong B.map (reflect p r q) ∙ B.unit))
        (Iso.fun ST.PathIdTrunc₀Iso e))
      λ e → T.rec (ST.squash₂ _ _)
        (λ q → cong ∣_∣₂ (rUnit _ ∙ cong (post (p ∙ sym r) ∙_) (sym q) ∙ cancel p r))
        (B.null-loop (V.loop r) (cong ∣_∣₂ (sym (V.natural r)) ∙ e))

  private
    abstract
      lift-loop : isSurjective h → (d : const∙ X Z ≡ const∙ X Z) →
        T.∥ Σ[ r ∈ Loop ] V.loop r ≡ d ∥₁
      lift-loop onto d = T.rec T.squash₁ (λ { (v , e) → select v e }) (onto ∣ B.map d ∣₂)
        where
        select : (v : fst (π'Gr (suc n) Y)) → fst h v ≡ ∣ B.map d ∣₂ →
          T.∥ Σ[ r ∈ Loop ] V.loop r ≡ d ∥₁
        select = ST.elim (λ _ → Cubical.Foundations.HLevels.isSetΠ λ _ → isProp→isSet T.squash₁)
          λ a e → let r = Iso.inv A.comparison a in
            T.map (λ q → r , sym (Iso.ret B.comparison (V.loop r))
              ∙ cong (Iso.inv B.comparison) (sym (V.natural r)
                ∙ cong (f ∘∙_) (Iso.sec A.comparison a) ∙ q) ∙ Iso.ret B.comparison d)
              (Iso.fun ST.PathIdTrunc₀Iso e)

  abstract
    onto : isSurjective h → T.∥ Null ∥₁ → (q : Target) → T.∥ Σ[ p ∈ Null ] send p ≡ q ∥₁
    onto surj base = ST.elim (λ _ → isProp→isSet T.squash₁)
      λ q → T.rec T.squash₁ (λ p → T.map
        (λ { (r , e) → p ∙ r , cong ∣_∣₂ (append p r ∙ cong (post p ∙_) e ∙ compPathl-cancel _ q) })
        (lift-loop surj (sym (post p) ∙ q))) base
