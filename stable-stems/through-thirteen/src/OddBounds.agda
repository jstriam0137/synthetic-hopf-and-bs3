{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddBounds where

-- A cyclic correction of order dividing 192, modulo the known
-- image, costs at most three values on any odd torsion subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; two; eight; sixteen; compose)
open import StemThree.FiniteFamilyBound
open import StemThree.TwoPrimaryReadout using (multiply)
import ThreeCosets
open IsGroupHom

module Parameters (a₂ a₄ a₈ a₁₆ a₂₅₆ : ℕ)
    (u₂ : (n : ℕ) → Inverse (suc (2 · n)) a₂)
    (u₄ : (n : ℕ) → Inverse (suc (2 · n)) a₄)
    (u₈ : (n : ℕ) → Inverse (suc (2 · n)) a₈)
    (u₁₆ : (n : ℕ) → Inverse (suc (2 · n)) a₁₆)
    (u₂₅₆ : (n : ℕ) → Inverse (suc (2 · n)) a₂₅₆) where
  private
    module Multiples (A : Group₀) where
      s : ℕ → fst A → fst A
      s n = pos n ℤ[ A ]·_
      up = s a₈ ∘ s a₂ ∘ s a₁₆ ∘ s a₄
      big = s a₂₅₆ ∘ s a₈ ∘ s a₈ ∘ up ∘ s a₂

  module At {D A B : Group₀} (comm : Comm B) (E : GroupHom D A) (h : GroupHom A B)
      (onto : (x : fst B) → isInIm h (pos a₂ ℤ[ B ]· x)) where
    private
      module X = GroupStr (snd A)
      module Y = GroupStr (snd B)
      module M = Multiples A
      module N = Multiples B
      r = compGroupHom h (Torsion.scale B comm a₂₅₆)
      t = compGroupHom E r
      eightfold = Torsion.scale B comm a₈

    Spans : fst A → Type₀
    Spans c = (x : fst A) → T.∥ Σ[ k ∈ ℤ ] isInIm E (M.s a₈ (M.up x X.· X.inv (k ℤ[ A ]· c))) ∥₁
    Line = T.∥ Σ[ c ∈ fst A ] Spans c × isInIm E (M.s a₈ (M.s (3 · a₈) c)) ∥₁

    private
      module With (c : fst A) (spans : Spans c) (order : isInIm E (M.s a₈ (M.s (3 · a₈) c))) where
        d = fst r (M.s a₈ (M.s a₈ c))
        a = compGroupHom h eightfold
        b = compGroupHom a eightfold
        p = compGroupHom b (Torsion.scale B comm a₂₅₆)

        abstract
          triple : isInIm t (N.s 3 d)
          triple = T.map (λ { (v , q) → v , cong (fst r)
            (q ∙ cong (M.s a₈) (multiply A c 3 a₈) ∙ sym (multiply A (M.s a₈ c) a₈ 3)
            ∙ cong (λ j → M.s j (M.s a₈ c)) (Cubical.Data.Nat.·-comm a₈ 3) ∙ multiply A (M.s a₈ c) 3 a₈)
            ∙ homPresℤ· r _ (pos 3) }) order

          amount : (x : fst A) → fst h (M.up x) ≡ N.up (fst h x)
          amount x = homPresℤ· h _ (pos a₈) ∙ cong (N.s a₈) (homPresℤ· h _ (pos a₂)
            ∙ cong (N.s a₂) (homPresℤ· h _ (pos a₁₆) ∙ cong (N.s a₁₆) (homPresℤ· h x (pos a₄))))

          scale : (x : fst A) → fst r (M.s a₈ (M.s a₈ x)) ≡ fst p x
          scale x = cong (N.s a₂₅₆) (homPresℤ· h _ (pos a₈) ∙ cong (N.s a₈) (homPresℤ· h x (pos a₈)))

          cover : (x : fst B) → T.∥ Σ[ k ∈ ℤ ] isInIm t (N.big x Y.· Y.inv (k ℤ[ B ]· d)) ∥₁
          cover x = T.rec T.squash₁ (λ { (u , e) → T.map (λ { (k , z) → k ,
            T.map (λ { (w , q) → (pos a₈ ℤ[ D ]· w) ,
             cong (fst r) (homPresℤ· E w (pos a₈) ∙ cong (M.s a₈) q)
             ∙ scale _ ∙ pres· (snd p) _ _
             ∙ cong₂ Y._·_ (cong (N.s a₂₅₆ ∘ N.s a₈ ∘ N.s a₈) (amount u ∙ cong N.up e))
               (presinv (snd p) _ ∙ cong Y.inv (homPresℤ· p c k ∙ cong (k ℤ[ B ]·_) (sym (scale c)))) }) z })
              (spans u) }) (onto x)

      module Odd (n : ℕ) where
        m = suc (2 · n)
        module U = Torsion B comm m
        module L = GroupStr (snd U.group)

        abstract
          inject : (k : ℕ) → Inverse m k → (x y : fst U.group) →
            N.s k (fst x) ≡ N.s k (fst y) → x ≡ y
          inject k (l , undo) (x , q) (y , w) e = kerGroup≡ U.scale
            (sym (undo B x q) ∙ cong (N.s l) e ∙ undo B y w)


        z : ℕ → fst U.group → fst U.group
        z k (x , q) = N.s k x , homPresℤ· U.scale x (pos k)
            ∙ cong (N.s k) q ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· B (pos k)
        abstract
          unique : (x y : fst U.group) → N.big (fst x) ≡ N.big (fst y) → x ≡ y
          unique x y e = inject a₂ (u₂ n) x y (cong fst
            (inject a₄ (u₄ n) (z a₂ x) (z a₂ y) (cong fst
            (inject a₁₆ (u₁₆ n) (z a₄ (z a₂ x)) (z a₄ (z a₂ y)) (cong fst
            (inject a₂ (u₂ n) (z a₁₆ (z a₄ (z a₂ x))) (z a₁₆ (z a₄ (z a₂ y))) (cong fst
            (inject a₈ (u₈ n) (v x) (v y) (cong fst
            (inject a₈ (u₈ n) (z a₈ (v x)) (z a₈ (v y)) (cong fst
            (inject a₈ (u₈ n) (w x) (w y) (cong fst
            (inject a₂₅₆ (u₂₅₆ n)
              (z a₈ (w x)) (z a₈ (w y)) e))))))))))))))
            where
            v w : fst U.group → fst U.group
            v = z a₂ ∘ z a₁₆ ∘ z a₄ ∘ z a₂
            w = z a₈ ∘ z a₈ ∘ v

    abstract
      image : {l : ℕ} → Line → ImageBound l (fst t) → ImageBound (3 · l) N.big
      image {l} line small = T.rec (isPropImageBound (3 · l) N.big) (λ { (c , sp , q) →
        ThreeCosets.Along.bound comm t (With.d c sp q) N.big small (With.triple c sp q) (With.cover c sp q) }) line

      bound : {l : ℕ} → Line → ImageBound l (fst t) → (n : ℕ) →
        Bound (3 · l) (fst (Torsion.group B comm (suc (2 · n))))
      bound line small n k f = T.map (λ { (label , ctrl) → label ,
        λ i j p → Odd.unique n (f i) (f j) (ctrl i j p) }) (image line small k (fst ∘ f))

open Parameters 2 4 8 16 256 two
  (λ n → compose {m = 2} {n = 2} (two n) (two n)) eight sixteen
  (λ n → compose {m = 16} {n = 16} (sixteen n) (sixteen n)) public
