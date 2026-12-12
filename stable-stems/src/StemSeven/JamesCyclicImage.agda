{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesCyclicImage where

-- A constructive subquotient argument. A finite family of powers
-- can be divided by two until there is an odd coefficient or every
-- coefficient vanishes. This avoids deciding membership in the image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; ·-comm; snotz)
open import Cubical.Data.Nat.Order using
  (_≤_; zero-≤; ≤0→≡0; ≤-suc; suc-≤-suc; pred-≤-pred)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; any?)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound
open import StemThree.TwoPrimaryReadout using (multiply)

private
  bit : ℕ → Fin 2
  bit zero = fzero
  bit (suc zero) = fone
  bit (suc (suc n)) = bit n

  half : ℕ → ℕ
  half zero = zero
  half (suc zero) = zero
  half (suc (suc n)) = suc (half n)

  smaller : (m n : ℕ) → m ≤ suc n → half m ≤ n
  smaller zero n _ = zero-≤
  smaller (suc zero) n _ = zero-≤
  smaller (suc (suc m)) zero p = Empty.rec (snotz (≤0→≡0 (pred-≤-pred p)))
  smaller (suc (suc m)) (suc n) p = suc-≤-suc
    (smaller m n (≤-suc (pred-≤-pred (pred-≤-pred p))))

  even : (m : ℕ) → ¬ (bit m ≡ fone) → m ≡ half m · 2
  even zero p = refl
  even (suc zero) p = Empty.rec (p refl)
  even (suc (suc m)) p = cong (suc ∘ suc) (even m p)

  module _ (G : Group₀) (x : fst G) (two : GroupStr._·_ (snd G) x x ≡ GroupStr.1g (snd G)) where
    module Vel = GroupStr (snd G)
    parity : (k : ℕ) → pos k ℤ[ G ]· x ≡ pos (fst (bit k)) ℤ[ G ]· x
    parity zero = refl
    parity (suc zero) = refl
    parity (suc (suc k)) = Vel.·Assoc x x _ ∙ cong (Vel._· (pos k ℤ[ G ]· x)) two
      ∙ Vel.·IdL _ ∙ parity k

  open IsGroupHom
  power : (G : Group₀) → ℕ → fst G → fst G
  power G m x = pos m ℤ[ G ]· x

module Argument {A B C : Group₀} (f : GroupHom A B) (g : GroupHom A C)
  (kernel : (x : fst A) → isInKer f x → isInKer g x) where
  private
    module U = GroupStr (snd A)
    module V = GroupStr (snd B)
    module W = GroupStr (snd C)

  abstract
    transfer : (x y : fst A) → fst f x ≡ fst f y → fst g x ≡ fst g y
    transfer x y p = sym (W.·IdR _) ∙ cong (fst g x W.·_) (sym (W.·InvL (fst g y)))
      ∙ W.·Assoc _ _ _ ∙ cong (W._· fst g y)
        (sym (pres· (snd g) x (U.inv y) ∙ cong (fst g x W.·_) (presinv (snd g) y))
          ∙ kernel (x U.· U.inv y)
            (pres· (snd f) x (U.inv y) ∙ cong₂ V._·_ p (presinv (snd f) y) ∙ V.·InvR _))
      ∙ W.·IdL _

  module Given (square : (x : fst A) → fst g x W.· fst g x ≡ W.1g) where
    module Family (l : ℕ) (a : Fin l → fst A) where
      h = fst g ∘ a
      Coefficients : ℕ → fst B → Type₀
      Coefficients n t = (i : Fin l) → Σ[ m ∈ ℕ ] (m ≤ n) × (fst f (a i) ≡ power B m t)

      private
        module Read (n : ℕ) (t : fst B) (coords : Coefficients n t) where
          k : Fin l → ℕ
          k i = fst (coords i)
          label = bit ∘ k

          interchange : (i j : Fin l) → power C (k j) (h i) ≡ power C (k i) (h j)
          interchange i j = sym (homPresℤ· g (a i) (pos (k j))) ∙
            transfer (power A (k j) (a i)) (power A (k i) (a j))
              (row i j ∙ cong (λ m → power B m t) (·-comm (k j) (k i)) ∙ sym (row j i))
            ∙ homPresℤ· g (a j) (pos (k i))
            where
            row : (i j : Fin l) → fst f (power A (k j) (a i)) ≡ power B (k j · k i) t
            row i j = homPresℤ· f (a i) (pos (k j))
              ∙ cong (power B (k j)) (snd (snd (coords i))) ∙ sym (multiply B t (k j) (k i))

          odd : (j : Fin l) → label j ≡ fone → Labels 2 h
          odd j p = label , λ i r q → calc i ∙ cong (λ u → power C (fst u) (h j)) q ∙ sym (calc r)
            where
            calc : (i : Fin l) → h i ≡ power C (fst (label i)) (h j)
            calc i = sym (parity C (h i) (square (a i)) (k j)
              ∙ cong (λ u → power C (fst u) (h i)) p ∙ W.·IdR (h i))
              ∙ interchange i j ∙ parity C (h j) (square (a j)) (k i)

      calculate : (n : ℕ) (t : fst B) → Coefficients n t → Labels 2 h
      calculate zero t coords = (λ _ → fzero) , λ i j _ →
        transfer (a i) (a j) (trivial i ∙ sym (trivial j))
        where
        trivial : (i : Fin l) → fst f (a i) ≡ V.1g
        trivial i = snd (snd (coords i)) ∙ cong (λ k → power B k t) (≤0→≡0 (fst (snd (coords i))))
      calculate (suc n) t coords with any? {n = l} {P = λ i → bit (fst (coords i)) ≡ fone}
        (λ i → discreteFin {2} _ _)
      ... | yes (j , p) = Read.odd (suc n) t coords j p
      ... | no all = calculate n (power B 2 t) (λ i → half (fst (coords i)) ,
        smaller _ _ (fst (snd (coords i))) , snd (snd (coords i))
        ∙ cong (λ m → power B m t) (even _ (λ p → all (i , p))) ∙ multiply B t _ 2)

    bound : (n : ℕ) (t : fst B) →
      ((x : fst A) → PT.∥ Σ[ m ∈ ℕ ] (m ≤ n) × (fst f x ≡ power B m t) ∥₁) →
      ImageBound 2 (fst g)
    bound n t cover l a = PT.map (Family.calculate l a n t) (finite-choice (cover ∘ a))
