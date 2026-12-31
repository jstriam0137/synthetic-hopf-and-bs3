{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenRimPassage where

-- The two degree-20 quaternionic axes exhaust π₂₀(S⁴)[3].
-- Hence π₂₀(J₂(S⁴)) is binary, and a divisibility test on π₂₁
-- of the stage only requires testing the inclusion S⁴ → J₂(S⁴).
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; invGroupEquiv; GroupEquiv→GroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesReading using (module M)
open import StemSeven.TorsionTransfer using (Comm; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimaryHeight using (cancel)
open import RelativeMultiple using (Killed)
open import PrimaryVanishing using (Free)
open import ChosenCharts using (C; K; _⊕_)
open import SaturatedKernel using (Hits; DividesKernel)
open import SaturatedImage using (covers; module Along)
import TernaryNineBound as B
import ScalarDivision
open IsGroupHom

U = π'Gr 19 (S₊∙ 4)
J = π'Gr 19 M.stage
p = M.Q.fib→A 19
i = M.Q.A→B 19
d = M.Q.B→fib 18
V = π'Gr 20 M.stage
module Read = M.InDegree 20
Chart = GroupEquiv (B.L ⊕ K ⊕ C 3) U

module At (e : Chart) (high : Hits 9 3 p) (low : Killed 2048 (π'Gr 18 M.Q.fib)) where
  private
    u = GroupEquiv→GroupHom (invGroupEquiv e)
    l : GroupHom U B.L
    l = compGroupHom u (fst , makeIsGroupHom (λ _ _ → refl))
    r : GroupHom U B.R
    r = compGroupHom u ((λ { (_ , (x , y) , z) → x , y , z }) , makeIsGroupHom (λ _ _ → refl))

    abstract
      joint : B.Separates l r
      joint x y a b = sym (secEq (fst e) x)
        ∙ cong (fst (fst e)) (≡-× a (≡-× (≡-× (cong fst b) (cong (λ q → fst (snd q)) b))
            (cong (λ q → snd (snd q)) b)))
        ∙ secEq (fst e) y

    module Axes = B.At l r joint idGroupEquiv idGroupEquiv
    abstract
      two : (x : fst U) → isInKer i (pos 2 ℤ[ U ]· x)
      two x = M.Q.Im-fib→A⊂Ker-A→B 19 _ (covers 3 9 p Axes.bound high _
        (sym (multiply U x 3 2) ∙ Axes.period-six x))

  abstract
    bound : Killed 4096 J
    bound x = multiply J x 2 2048 ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
      cong (pos 2 ℤ[ J ]·_) (sym t) ∙ sym (homPresℤ· i v (pos 2)) ∙ two v })
      (M.Q.Ker-B→fib⊂Im-A→B 18 _ (homPresℤ· d x (pos 2048) ∙ low _))

    free : Free 3 J
    free x t = cancel {J} 3 4096 (inverse 3 4096 1 1365 refl) x t (bound x)

module To {H : Group₀} (c : Comm H) (r : GroupHom (π'Gr 21 (S₊∙ 5)) H) where
  module D = ScalarDivision.At H c 3
  private
    module A = Along 3 c (M.Q.A→B 20) (M.Q.B→fib 19) p
      (M.Q.Ker-B→fib⊂Im-A→B 19) (M.Q.Im-B→fib⊂Ker-fib→A 19)
      (M.Q.Ker-fib→A⊂Im-B→fib 19) (compGroupHom Read.realize r)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  E = suspMapπ'Hom {A = S₊∙ 4} 20

  abstract
    divide : DividesKernel 3 p →
      ((x : fst (π'Gr 20 (S₊∙ 4))) → D.Has (fst r (fst E x))) →
      (x : fst V) → D.Has (fst r (fst Read.realize x))
    divide ker initial = A.divide
      (λ x → subst D.Has (cong (fst r) (sym (Read.realize-bottom x))) (initial x)) ker
