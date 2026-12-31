{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SaturatedKernel where

-- A bounded family of elements killed by p generates a group modulo
-- multiples of p. If all its possible labels occur in a reduced image,
-- the kernel is divisible by p, even without finite generation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; zero; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import ThreeByThree using (send; Period)
open import StemThree.FiniteFamilyBound
open IsGroupHom
open import PrimeTransfer using (Reduced)
open import StemThree.BoundExhaustion using (exhausts)

Part : ℕ → Group₀ → Type₀
Part p G = Σ[ x ∈ fst G ] Period p G x

DividesKernel : (p : ℕ) {A B : Group₀} → GroupHom A B → Type₀
DividesKernel p {A} f = (x : fst A) → isInKer f x →
  T.∥ Σ[ y ∈ fst A ] (pos p ℤ[ A ]· y ≡ x) × isInKer f y ∥₁

record Hits (n p : ℕ) {A B : Group₀} (f : GroupHom A B) : Type₀ where
  field
    elem : Fin n → fst B
    distinct : {i j : Fin n} → elem i ≡ elem j → i ≡ j
    small : (i : Fin n) → Period p B (elem i)
    image : (i : Fin n) → isInIm f (elem i)

module At (n p : ℕ) {A B : Group₀} (a : Comm A) (b : Comm B) (f : GroupHom A B)
  (r : Reduced p B) (h : Hits n p f) (D : Type₀) (upper : Bound n D) (u : D → fst A)
  (t : (d : D) → Period p A (u d)) where
  module A = GroupStr (snd A)
  module B = GroupStr (snd B)
  private
    scale = Torsion.scale B b p

  Decomposition : Type₀
  Decomposition = (x : fst A) → T.∥ Σ[ d ∈ D ] Σ[ y ∈ fst A ] u d A.· (pos p ℤ[ A ]· y) ≡ x ∥₁

  module Via (cover : Decomposition) where
    private
      open Hits h
      v = fst f ∘ u
      choices : Type₀
      choices = (i : Fin n) → Σ[ d ∈ D ] v d ≡ elem i

      abstract
        split : (d : D) (y : fst A) → Period p B (fst f (u d A.· (pos p ℤ[ A ]· y))) →
          Period p B (fst f y)
        split d y e = r _ (sym (B.·IdL _) ∙ cong₂ B._·_ (sym (send {n = p} f _ (t d)))
            (cong (fst scale) (sym (homPresℤ· f y (pos p))))
          ∙ sym (pres· (snd scale) _ _) ∙ cong (fst scale) (sym (pres· (snd f) _ _)) ∙ e)

        choose : T.∥ choices ∥₁
        choose = finite-choice λ i → T.rec T.squash₁ (λ { (x , q) → T.map
          (λ { (d , y , e) → d , sym (B.·IdR _) ∙ cong (v d B.·_)
              (sym (homPresℤ· f y (pos p) ∙ split d y
                (cong (fst scale ∘ fst f) e ∙ cong (fst scale) q ∙ small i)))
            ∙ sym (pres· (snd f) _ _) ∙ cong (fst f) e ∙ q }) (cover x) }) (image i)

        mono : (d e : D) → v d ≡ v e → u d ≡ u e
        mono d e q = T.rec (A.is-set _ _) descend choose
          where
          descend : choices → u d ≡ u e
          descend k = T.rec2 (A.is-set _ _) (λ { (i , l) (j , w) →
            cong u (sym l ∙ cong (fst ∘ k) (distinct (sym (snd (k i)) ∙ cong v l ∙ q
              ∙ cong v (sym w) ∙ snd (k j))) ∙ w) }) (all d) (all e)
            where
            all : (d : D) → T.∥ Σ[ i ∈ Fin n ] fst (k i) ≡ d ∥₁
            all = exhausts upper (fst ∘ k) λ {i} {j} s → distinct (sym (snd (k i))
              ∙ cong v s ∙ snd (k j))

        avoid : (z : fst A) → Period p B (fst f z) →
          T.∥ Σ[ w ∈ fst A ] (pos p ℤ[ A ]· w ≡ pos p ℤ[ A ]· z) × isInKer f w ∥₁
        avoid z s = T.map (λ { (d , y , e) → (pos p ℤ[ A ]· y) ,
          (sym (A.·IdL _) ∙ cong (A._· _) (sym (t d))
            ∙ sym (pres· (snd (Torsion.scale A a p)) _ _) ∙ cong (pos p ℤ[ A ]·_) e) ,
          homPresℤ· f y (pos p) ∙ split d y (cong (fst scale ∘ fst f) e ∙ s) }) (cover z)

    abstract
      divide : (o : D) → u o ≡ A.1g → DividesKernel p f
      divide o unit x q = T.rec T.squash₁ (λ { (d , y , e) → adjust d y e }) (cover x)
        where
        adjust : (d : D) (y : fst A) → u d A.· (pos p ℤ[ A ]· y) ≡ x →
          T.∥ Σ[ z ∈ fst A ] (pos p ℤ[ A ]· z ≡ x) × isInKer f z ∥₁
        adjust d y e = T.map (λ { (z , s , k) → z , (s ∙ sym (A.·IdL _)
          ∙ cong (A._· _) (sym (mono d o (zero-d ∙ sym (cong (fst f) unit ∙ pres1 (snd f))) ∙ unit))
          ∙ e) , k }) (avoid y sy)
          where
          sy : Period p B (fst f y)
          sy = split d y (cong (fst scale) (cong (fst f) e ∙ q) ∙ pres1 (snd scale))
          zero-d : v d ≡ B.1g
          zero-d = sym (B.·IdR _) ∙ cong (v d B.·_) (sym (homPresℤ· f y (pos p) ∙ sy))
            ∙ sym (pres· (snd f) _ _) ∙ cong (fst f) e ∙ q
