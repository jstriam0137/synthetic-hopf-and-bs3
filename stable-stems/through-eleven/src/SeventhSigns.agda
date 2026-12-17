{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhSigns where

-- Carry one system of the three companion brackets through the
-- stable range. The outside placements agree after multiplying by
-- 80, while the middle placement has the opposite residue.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import MarkedSeventh using (seventh-stem)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import Cubical.HITs.Susp using (suspFun∙)
open import ThirdStageRaise using (step)
open import BetaOne as B using (α₁)
import HigherStems.Toda as Toda
import TodaSuspension
import ThirdSigned as Base
import ThirdMiddle
import StemSeven.TorsionTransfer
import ThirdAddition
import BetaTriple
open ST using (∣_∣₂)
open IsGroupHom

open import Cubical.Data.Nat using (_∸_)
open import StableStems.Range using (suspension-step)
F : ℕ → Type₀
F k = S₊∙ (12 + k) →∙ S₊∙ (9 + k)
module At (k : ℕ) (a : F k) (b : F (3 + k)) where
  G = π'Gr (15 + k) (S₊∙ (9 + k))
  module A = GroupStr (snd G)
  l = degree (8 + k) 3
  m = degree (11 + k) 3
  r = degree (14 + k) 3
  module L = Toda.Bracket l a b
  module M = Toda.Bracket a m b
  module R = Toda.Bracket a b r

  record Signs : Type₀ where
    field
      left : L.Candidate
      middle : M.Candidate
      right : R.Candidate
    x = pos 80 ℤ[ G ]· fst left
    y = pos 80 ℤ[ G ]· fst middle
    z = pos 80 ℤ[ G ]· fst right
    field
      live : ¬ (y ≡ A.1g)
      front : y A.· x ≡ A.1g
      back : z A.· y ≡ A.1g

    abstract
      same : z ≡ x
      same = GroupTheory.·CancelR G y (back ∙ sym front
        ∙ Cubical.Homotopy.Group.Base.π'-comm (14 + k) {A = S₊∙ (9 + k)} y x)

private
  module Initial where
    a = α₁ 4
    b = α₁ 7
    open At 0 a b
    abstract
      start : ∣ l ∘∙ a ∣₂ ≡ 1π' 12
      start = cong (fst (π'∘∙Hom 11 l)) (sym (B.step 3)) ∙ target-degree (α₁ 3) 3
        ∙ cong (pos 3 ℤ[ π'Gr 11 (S₊∙ 9) ]·_) (B.step 3) ∙ B.three 4

      choose : R.Candidate → T.∥ Signs ∥₁
      choose v = T.rec T.squash₁ (λ u →
        T.map (λ { (x , y , z , _) → record
          { left = x ; middle = z ; right = y ; live = ThirdMiddle.live z
          ; front = sym (pres· (snd Base.read) _ _) ∙ Base.left-sum z x
          ; back = sym (pres· (snd Base.read) _ _) ∙ Base.post y z } })
          (ThirdAddition.addition u v))
        (L.inhabited (Iso.fun ST.PathIdTrunc₀Iso start) (T.map (λ z → fst (fst z)) (snd v)))

  module Rise (k : ℕ) (a : F k) (b : F (3 + k)) (a' : F (suc k)) (b' : F (4 + k))
    (p : ∣ suspFun∙ (fst a) ∣₂ ≡ ∣ a' ∣₂) (q : ∣ suspFun∙ (fst b) ∣₂ ≡ ∣ b' ∣₂)
    (range : ((8 + k) + (9 + k)) ∸ (15 + k) ≡ k + 2)
    (s : At.Signs k a b) where
    open At k a b
    module V = At (suc k) a' b'
    open Signs s
    E = suspension-step (15 + k) (8 + k) k range
    e = fst (fst E)
    t = V.A.inv
    open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
    abstract
      minus : (x : fst G) → pos 80 ℤ[ V.G ]· t (e x) ≡ t (e (pos 80 ℤ[ G ]· x))
      minus x = cong (pos 80 ℤ[ V.G ]·_) (sym (presinv (snd E) x))
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom E) _ (pos 80))
        ∙ cong e (presinv (snd (StemSeven.TorsionTransfer.Torsion.scale G
          (Cubical.Homotopy.Group.Base.π'-comm (14 + k) {A = S₊∙ (9 + k)}) 80)) _)
        ∙ presinv (snd E) _

      carry : (x y : fst G) → (pos 80 ℤ[ G ]· x) A.· (pos 80 ℤ[ G ]· y) ≡ A.1g →
        (pos 80 ℤ[ V.G ]· t (e x)) V.A.· (pos 80 ℤ[ V.G ]· t (e y)) ≡ V.A.1g
      carry x y p = cong₂ V.A._·_ (minus x) (minus y)
        ∙ Cubical.Homotopy.Group.Base.π'-comm (15 + k) {A = S₊∙ (10 + k)} _ _
        ∙ sym (GroupTheory.invDistr V.G _ _) ∙ cong t (sym (pres· (snd E) _ _)
          ∙ cong e p ∙ pres1 (snd E)) ∙ GroupTheory.inv1g V.G

      nz : ¬ (pos 80 ℤ[ V.G ]· t (e (fst middle)) ≡ V.A.1g)
      nz p = live (sym (retEq (fst E) _) ∙ cong (invEq (fst E))
        (sym (GroupTheory.invInv V.G _) ∙ cong t (sym (minus (fst middle)) ∙ p)
          ∙ GroupTheory.inv1g V.G ∙ sym (pres1 (snd E))) ∙ retEq (fst E) _)
    module Up = TodaSuspension.Between
    next : V.Signs
    next = record
      { left = _ , Up.member-at l a b V.l a' b' (ordinary-degree-class (8 + k) 3)
          p q _ (snd left)
      ; middle = _ , Up.member-at a m b a' V.m b' p
          (ordinary-degree-class (11 + k) 3) q _ (snd middle)
      ; right = _ , Up.member-at a b r a' b' V.r p
          q (ordinary-degree-class (14 + k) 3) _ (snd right)
      ; front = carry (fst middle) (fst left) front
      ; back = carry (fst right) (fst middle) back
      ; live = nz }

module First = At 4 (α₁ 8) (α₁ 11)
module Next = At 5 (α₁ 9) (α₁ 12)
module Last = At 8 (α₁ 12) (α₁ 15)

private
  module Start = At 0 (α₁ 4) (α₁ 7)
  start : T.∥ Start.Signs ∥₁
  start = T.rec T.squash₁ Initial.choose BetaTriple.exists

  module Up0 = Rise 0 (α₁ 4) (α₁ 7) (α₁ 5) (α₁ 8) (step 4) (step 7) refl
  module Up1 = Rise 1 (α₁ 5) (α₁ 8) (α₁ 6) (α₁ 9) (step 5) (step 8) refl
  module Up2 = Rise 2 (α₁ 6) (α₁ 9) (α₁ 7) (α₁ 10) (step 6) (step 9) refl
  module Up3 = Rise 3 (α₁ 7) (α₁ 10) (α₁ 8) (α₁ 11) (step 7) (step 10) refl
  module Up4 = Rise 4 (α₁ 8) (α₁ 11) (α₁ 9) (α₁ 12) (step 8) (step 11) refl
  module Up5 = Rise 5 (α₁ 9) (α₁ 12) (α₁ 10) (α₁ 13) (step 9) (step 12) refl
  module Up6 = Rise 6 (α₁ 10) (α₁ 13) (α₁ 11) (α₁ 14) (step 10) (step 13) refl
  module Up7 = Rise 7 (α₁ 11) (α₁ 14) (α₁ 12) (α₁ 15) (step 11) (step 14) refl

abstract
  first : T.∥ First.Signs ∥₁
  first = T.map (λ x → Up3.next (Up2.next (Up1.next (Up0.next x)))) start

  last : T.∥ Last.Signs ∥₁
  last = T.map (λ x → Up7.next (Up6.next (Up5.next (Up4.next x)))) first

  next-middle : (s : First.Signs) → Σ[ m ∈ Next.M.Candidate ]
    pos 80 ℤ[ Next.G ]· fst m ≡ fst (fst (Stem.step 7 4)) (First.Signs.x s)
  next-middle s = Next.Signs.middle (Up4.next s) , Up4.minus s (fst (First.Signs.middle s))
    ∙ sym (presinv (snd (Stem.step 7 4)) (First.Signs.y s))
    ∙ cong (fst (fst (Stem.step 7 4))) (sym (GroupTheory.invUniqueR First.G (First.Signs.front s)))
