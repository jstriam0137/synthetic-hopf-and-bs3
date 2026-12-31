{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicResidueTest where

-- A detector with values in a cyclic group of exponent three
-- which is nonzero on an entire fibre must annihilate the kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-distribˡ; ·-distribʳ; +-suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

private
  Div : ℕ → Type₀
  Div k = Σ[ n ∈ ℕ ] k ≡ n · 3
  Unit : ℕ → Type₀
  Unit k = Σ[ i ∈ ℕ ] Σ[ j ∈ ℕ ] i · k ≡ suc (j · 3)

  abstract
    decide : (k : ℕ) → Div k ⊎ Unit k
    decide 0 = inl (0 , refl)
    decide 1 = inr (1 , 0 , refl)
    decide 2 = inr (2 , 1 , refl)
    decide (suc (suc (suc k))) with decide k
    ... | inl (j , e) = inl (suc j , cong (3 +_) e)
    ... | inr (i , j , e) = inr (i , i + j , sym (·-distribˡ i 3 k)
      ∙ cong (i · 3 +_) e ∙ +-suc (i · 3) (j · 3) ∙ cong suc (·-distribʳ i j 3))

module On {K Z : Group₀} (n : ℕ) (e : GroupEquiv (ℤGroup/ suc n) K)
  (f : GroupHom K Z) (period : (v : fst K) → pos 3 ℤ[ Z ]· fst f v ≡ GroupStr.1g (snd Z)) where
  private
    module C = Chart n K e
    module B = GroupStr (snd Z)
    z = fst f C.generator
    index : fst K → ℕ
    index v = fst (invEq (fst e) v)

    abstract
      value : (x : fst K) → fst f x ≡ pos (index x) ℤ[ Z ]· z
      value x = cong (fst f) (sym (C.generates x)) ∙ homPresℤ· f C.generator (pos (index x))

      choose : (x y : fst K) → isInKer f x ⊎ (Σ[ t ∈ ℕ ] fst f y ≡ pos t ℤ[ Z ]· fst f x)
      choose x y with decide (index x)
      ... | inl (i , q) = inl (value x ∙ cong (λ j → pos j ℤ[ Z ]· z) q ∙ multiply Z z i 3
          ∙ cong (pos i ℤ[ Z ]·_) (period C.generator) ∙ rUnitℤ· Z (pos i))
      ... | inr (i , j , q) = inr (index y · i , value y ∙ cong (pos (index y) ℤ[ Z ]·_)
          (sym (snd (inverse 3 (index x) i j q) Z z (period C.generator))
           ∙ cong (pos i ℤ[ Z ]·_) (sym (value x))) ∙ sym (multiply Z (fst f x) (index y) i))

  module Along {H A : Group₀} (p : GroupHom H A) (q : GroupHom H K)
    (v : fst H) where
    g = compGroupHom q f
    private
      module X = GroupStr (snd H)
      module Y = GroupStr (snd A)

    abstract
      vanish : ((u : fst H) → fst p u ≡ fst p v → isInKer g u → (x : fst H) → isInKer g x)
        → (x : fst H) → isInKer p x → isInKer g x
      vanish detects x k with choose (fst q x) (fst q v)
      ... | inl a = a
      ... | inr (m , a) = detects (v X.· X.inv y)
        (pres· (snd p) v _ ∙ cong (fst p v Y.·_)
          (presinv (snd p) y ∙ cong Y.inv (homPresℤ· p x (pos m)
            ∙ cong (pos m ℤ[ A ]·_) k ∙ rUnitℤ· A (pos m)) ∙ GroupTheory.inv1g A) ∙ Y.·IdR _)
        (pres· (snd g) v _ ∙ cong₂ B._·_ (a ∙ sym (homPresℤ· g x (pos m)))
          (presinv (snd g) y) ∙ B.·InvR _) x
        where
        y : fst H
        y = pos m ℤ[ H ]· x
