{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CompressRows where

-- Every disjoint row uses eight labels. A maximal disjoint family
-- therefore turns 24 labels into three, without deciding equality
-- in the group being counted.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc; toℕ-injective; any?)
open import Cubical.Data.Fin.Properties using (discreteFin; pigeonhole; Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import StemThree.FiniteFamilyBound using (Labels)

module For {B : Type₀} {l : ℕ} (f : Fin l → B)
  (c : Fin l → Fin 8 → Fin 24)
  (mono : (i : Fin l) (a b : Fin 8) → c i a ≡ c i b → a ≡ b)
  (sound : (i j : Fin l) (a b : Fin 8) → c i a ≡ c j b → f i ≡ f j) where

  private
    ¬? : {X : Type₀} → Dec X → Dec (¬ X)
    ¬? (yes x) = no (λ f → f x)
    ¬? (no p) = yes p

    Rows : ℕ → Type₀
    Rows d = Σ[ r ∈ (Fin d → Fin l) ] ((i j : Fin d) (a b : Fin 8) →
      c (r i) a ≡ c (r j) b → i ≡ j)

    module More {d : ℕ} (u : Rows d) where
      r = fst u
      Hit : Fin l → Type₀
      Hit i = Σ[ j ∈ Fin d ] Σ[ a ∈ Fin 8 ] Σ[ b ∈ Fin 8 ] c i a ≡ c (r j) b

      hit? : (i : Fin l) → Dec (Hit i)
      hit? i = any? λ j → any? λ a → any? λ b → discreteFin (c i a) (c (r j) b)

      add : (i : Fin l) → ¬ Hit i → Rows (suc d)
      add i fresh = t , check
        where
        t : Fin (suc d) → Fin l
        t (0 , _) = i
        t (suc j , p) = r (j , p)

        check : (j k : Fin (suc d)) (a b : Fin 8) → c (t j) a ≡ c (t k) b → j ≡ k
        check (0 , _) (0 , _) a b e = toℕ-injective {k = suc d} refl
        check (0 , _) (suc j , p) a b e = Empty.rec (fresh ((j , p) , a , b , e))
        check (suc j , p) (0 , _) a b e = Empty.rec (fresh ((j , p) , b , a , sym e))
        check (suc j , p) (suc k , q) a b e = cong fsuc (snd u (j , p) (k , q) a b e)

      done : ((i : Fin l) → Hit i) → Labels d f
      done hits = (λ i → fst (hits i)) , λ i j p →
        eq i (hits i) ∙ cong (f ∘ r) p ∙ sym (eq j (hits j))
        where
        eq : (i : Fin l) (x : Hit i) → f i ≡ f (r (fst x))
        eq i (k , a , b , p) = sound i (r k) a b p

      choose : (i : Fin l) → ¬ (Σ[ j ∈ Fin l ] ¬ Hit j) → Dec (Hit i) → Hit i
      choose i h (yes x) = x
      choose i h (no p) = Empty.rec (h (i , p))

      decide : Dec (Σ[ j ∈ Fin l ] ¬ Hit j) → Labels d f ⊎ Rows (suc d)
      decide (yes (i , p)) = inr (add i p)
      decide (no h) = inl (done (λ i → choose i h (hit? i)))

      extend : Labels d f ⊎ Rows (suc d)
      extend = decide (any? {n = l} {P = λ j → ¬ Hit j} (λ i → ¬? (hit? i)))

    start : Rows 0
    start = (λ { (_ , ()) }) , λ { (_ , ()) }

    find : (d : ℕ) → Labels d f ⊎ Rows (suc d)
    find 0 = More.extend start
    find (suc d) with find d
    ... | inr r = More.extend r
    ... | inl (t , p) = inl ((fsuc ∘ t) , λ i j e → p i j (toℕ-injective {k = d}
      (Cubical.Data.Nat.injSuc (cong fst e))))

    no-inj : (entry : Fin 4 × Fin 8 → Fin 24) →
      ((x y : Fin 4 × Fin 8) → entry x ≡ entry y → x ≡ y) → Empty.⊥
    no-inj entry inj = bad (pigeonhole {m = 24} {n = 32} (7 , refl) (entry ∘ Iso.inv code))
      where
      code : Iso (Fin 4 × Fin 8) (Fin 32)
      code = Iso-Fin×Fin-Fin· {n = 4} {m = 8}
      bad : (Σ[ i ∈ Fin 32 ] Σ[ j ∈ Fin 32 ] (¬ i ≡ j) ×
        (entry (Iso.inv code i) ≡ entry (Iso.inv code j))) → Empty.⊥
      bad (i , j , diff , p) = diff (sym (Iso.sec code i)
        ∙ cong (Iso.fun code) (inj (Iso.inv code i) (Iso.inv code j) p) ∙ Iso.sec code j)

    full : ¬ Rows 4
    full (r , distinct) = no-inj entry equal
      where
      entry : Fin 4 × Fin 8 → Fin 24
      entry (i , a) = c (r i) a
      equal : (x y : Fin 4 × Fin 8) → entry x ≡ entry y → x ≡ y
      equal (i , a) (j , b) e = ≡-× same (mono (r i) a b
        (e ∙ cong (λ k → c (r k) b) (sym same)))
        where
        same = distinct i j a b e

  abstract
    three : Labels 3 f
    three = finish (find 3)
      where
      finish : Labels 3 f ⊎ Rows 4 → Labels 3 f
      finish (inl p) = p
      finish (inr r) = Empty.rec (full r)
