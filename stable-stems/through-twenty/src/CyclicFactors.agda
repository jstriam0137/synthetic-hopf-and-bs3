{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CyclicFactors where

-- Assemble invariant factors from primary coordinates. We keep track of
-- the chosen units, so these changes of basis can also be used for products.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; idGroupEquiv; invGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
  renaming (compGroupEquiv to _then_; GroupEquivDirProd to _pair_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (Inverse; inverse)
open import ChosenCharts using (C; _⊕_)
import CoprimeCyclic

-- Move an unchanged factor past the outer component.
across : {A B D : Group₀} → GroupEquiv ((A ⊕ B) ⊕ D) ((A ⊕ D) ⊕ B)
across = isoToEquiv (iso (λ { ((a , b) , d) → (a , d) , b })
                         (λ { ((a , d) , b) → (a , b) , d })
                         (λ _ → refl) (λ _ → refl)) , makeIsGroupHom (λ _ _ → refl)

front : {A B D : Group₀} → GroupEquiv (A ⊕ B ⊕ D) (B ⊕ A ⊕ D)
front = isoToEquiv (iso (λ { (a , b , d) → b , a , d })
                        (λ { (b , a , d) → a , b , d })
                        (λ _ → refl) (λ _ → refl)) , makeIsGroupHom (λ _ _ → refl)

insert : {A B D F : Group₀} → GroupEquiv (A ⊕ D) F → GroupEquiv (A ⊕ B ⊕ D) (B ⊕ F)
insert e = front then (idGroupEquiv pair e)

module Split6 = CoprimeCyclic.At 0 1 (inverse 2 3 1 1 refl)
module Split12 = CoprimeCyclic.At 2 1 (inverse 4 3 3 2 refl)
module Split15 = CoprimeCyclic.At 1 3 (inverse 3 5 2 3 refl)
module Split24 = CoprimeCyclic.At 6 1 (inverse 8 3 3 1 refl)
module Split48 = CoprimeCyclic.At 14 1 (inverse 16 3 11 2 refl)
module Split2520 = CoprimeCyclic.At 502 3 (inverse 504 5 101 1 refl)

module WithFifteen (d : ℕ) (u : Inverse (2 + d) 15) where
  private
    m = 2 + d
    module A = CoprimeCyclic.At d 13 u

  split : GroupEquiv (C (m · 15)) (C m ⊕ C 3 ⊕ C 5)
  split = A.chart then (idGroupEquiv pair Split15.chart)

  chart : GroupEquiv (C (m · 15) ⊕ C 2) ((C m ⊕ C 2) ⊕ C 3 ⊕ C 5)
  chart = (split pair idGroupEquiv) then across

  abstract
    unit : fst (fst split) fone ≡ (fone , fone , fone)
    unit = cong (fst (fst (idGroupEquiv pair Split15.chart))) A.at-one
      ∙ ≡-× refl Split15.at-one

    first : fst (fst chart) (fone , fzero) ≡ ((fone , fzero) , fone , fone)
    first i = (fst (unit i) , fzero) , snd (unit i)

    second : fst (fst chart) (fzero , fone) ≡ ((fzero , fone) , fzero , fzero)
    second i = (fst (zero i) , fone) , snd (zero i)
      where
      zero : fst (fst split) fzero ≡ (fzero , fzero , fzero)
      zero = IsGroupHom.pres1 (snd split)

module Split30 = WithFifteen 0 (inverse 2 15 1 7 refl)
module Split60 = WithFifteen 2 (inverse 4 15 3 11 refl)
module Split120 = WithFifteen 6 (inverse 8 15 7 13 refl)
module Split240 = WithFifteen 14 (inverse 16 15 15 14 refl)
module Split480 = WithFifteen 30 (inverse 32 15 15 7 refl)

-- Exact order of a chosen cyclic summand, with arbitrary complement.
module Axis (d : ℕ) {L H : Group₀} (e : GroupEquiv (C (2 + d) ⊕ L) H) where
  private
    M = C (2 + d)
    module A = Chart (suc d) M idGroupEquiv
    module B = GroupStr (snd L)
    module Y = GroupStr (snd H)
    i : GroupHom M (M ⊕ L)
    i = (λ x → x , B.1g) , makeIsGroupHom (λ x y j → GroupStr._·_ (snd M) x y , sym (B.·IdR B.1g) j)
    p : GroupHom (M ⊕ L) M
    p = fst , makeIsGroupHom λ _ _ → refl
    include = compGroupHom i (GroupEquiv→GroupHom e)
    project = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e)) p

  point : fst H
  point = fst (fst e) (fone , B.1g)

  abstract
    period : pos (2 + d) ℤ[ H ]· point ≡ Y.1g
    period = sym (homPresℤ· include fone (pos (2 + d)))
      ∙ cong (fst include) (A.period fone) ∙ IsGroupHom.pres1 (snd include)

    detects : (n : ℕ) → pos n ℤ[ H ]· point ≡ Y.1g → n mod (2 + d) ≡ 0
    detects n z = A.detect n
      (cong (pos n ℤ[ M ]·_) (sym (cong fst (retEq (fst e) (fone , B.1g))))
        ∙ sym (homPresℤ· project point (pos n))
        ∙ cong (fst project) z ∙ IsGroupHom.pres1 (snd project))
