{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThreeCosets where

-- A cyclic correction whose triple is in an image costs at most
-- three labels. No finiteness of either group is assumed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound
open IsGroupHom

open import StemSeven.TorsionTransfer using (Comm)
module Along {A B : Group₀} (comm : Comm B) (f : GroupHom A B) (d : fst B) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module G = GroupTheory B
    a : Fin 3 → fst B
    a (0 , _) = Y.1g
    a (1 , _) = d
    a (2 , _) = Y.inv d
    a (suc (suc (suc _)) , ())

    chart : Fin 3 × fst A → fst B
    chart (i , v) = a i Y.· fst f v
    Member : fst B → Type₀
    Member x = Σ[ u ∈ Fin 3 × fst A ] chart u ≡ x
    unit : (i : Fin 3) → Member (a i)
    unit i = (i , X.1g) , cong (a i Y.·_) (pres1 (snd f)) ∙ Y.·IdR _

    module At (u : fst A) (p : fst f u ≡ pos 3 ℤ[ B ]· d) where
      twice : Y.inv d Y.· fst f u ≡ d Y.· d
      twice = cong (Y.inv d Y.·_) p ∙ Y.·Assoc _ _ _ ∙ cong (Y._· (pos 2 ℤ[ B ]· d)) (Y.·InvL d)
        ∙ Y.·IdL _ ∙ cong (d Y.·_) (Y.·IdR _)
      up : (i : Fin 3) → Member (d Y.· a i)
      up (0 , _) = ((1 , tt) , X.1g) , cong (d Y.·_) (pres1 (snd f))
      up (1 , _) = ((2 , tt) , u) , twice
      up (2 , _) = ((0 , tt) , X.1g) , snd (unit (0 , tt)) ∙ sym (Y.·InvR d)
      up (suc (suc (suc _)) , ())
      down : (i : Fin 3) → Member (Y.inv d Y.· a i)
      down (0 , _) = ((2 , tt) , X.1g) , cong (Y.inv d Y.·_) (pres1 (snd f))
      down (1 , _) = ((0 , tt) , X.1g) , snd (unit (0 , tt)) ∙ sym (Y.·InvL d)
      down (2 , _) = ((1 , tt) , X.inv u) , cong (d Y.·_) (presinv (snd f) u)
        ∙ comm _ _ ∙ cong (Y.inv (fst f u) Y.·_) (sym (G.invInv d))
        ∙ sym (G.invDistr (Y.inv d) (fst f u)) ∙ cong Y.inv twice ∙ G.invDistr d d
      down (suc (suc (suc _)) , ())

      move : (z : fst B) → ((i : Fin 3) → Member (z Y.· a i)) →
        {x : fst B} → Member x → Member (z Y.· x)
      move z step ((i , x) , q) with step i
      ... | (j , y) , r = (j , y X.· x) , cong (a j Y.·_) (pres· (snd f) y x)
        ∙ Y.·Assoc _ _ _ ∙ cong (Y._· fst f x) r ∙ sym (Y.·Assoc _ _ _) ∙ cong (z Y.·_) q

      powers : (k : ℤ) → Member (k ℤ[ B ]· d)
      powers (pos zero) = unit (0 , tt)
      powers (pos (suc n)) = move d up (powers (pos n))
      powers (negsuc zero) = unit (2 , tt)
      powers (negsuc (suc n)) = move (Y.inv d) down (powers (negsuc n))

      cover : (y : fst B) (k : ℤ) → isInIm f (y Y.· Y.inv (k ℤ[ B ]· d)) → T.∥ Member y ∥₁
      cover y k q = T.map (λ { (v , t) → place v t (powers k) }) q
        where
        place : (v : fst A) → fst f v ≡ y Y.· Y.inv (k ℤ[ B ]· d) → Member (k ℤ[ B ]· d) → Member y
        place v t ((i , z) , e) = (i , z X.· v) , cong (a i Y.·_) (pres· (snd f) z v)
          ∙ Y.·Assoc _ _ _ ∙ cong₂ Y._·_ e t ∙ comm _ _ ∙ sym (Y.·Assoc _ _ _)
          ∙ cong (y Y.·_) (Y.·InvL _) ∙ Y.·IdR _

  abstract
    bound : {C : Type₀} {m : ℕ} (h : C → fst B) → ImageBound m (fst f) →
      isInIm f (pos 3 ℤ[ B ]· d) →
      ((x : C) → T.∥ Σ[ k ∈ ℤ ] isInIm f (h x Y.· Y.inv (k ℤ[ B ]· d)) ∥₁) →
      ImageBound (3 · m) h
    bound {m = m} h small triple spans = image-via h chart
      (λ x → T.rec2 T.squash₁ (λ { (u , p) (k , q) → At.cover u p (h x) k q }) triple (spans x))
      (λ l g → T.map (λ { (label , ctrl) → (λ i → pair-label (fst (g i) , label i)) ,
        λ i j p → let e = pair-label-injective p in cong₂ Y._·_ (cong a (cong fst e))
          (ctrl i j (cong snd e)) }) (small l (snd ∘ g)))
