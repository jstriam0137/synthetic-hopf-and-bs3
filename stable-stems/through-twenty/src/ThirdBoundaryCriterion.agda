{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirdBoundaryCriterion where

-- An element of order eight one degree up has a boundary of order
-- at least four, since the James invariant is killed by two. This
-- supplies the long direction in the suspension kernel on S².

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; Inverse; inverse; compose; two)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import MultipleLift using (Divides)
open import PrimeTransfer using (Reduced)
open import PlaneExtension using (Line)
open import LoopDetection using (Mod)
open import OrderedEHP using (module L)
import TorsionLifts
import BinaryEHPKernel
import LoopCancellation
import OrderedEHP
import BinaryExponent
import ReducedOddPeriod
import ShortLongKernel as Short
open IsGroupHom

X = π'Gr 21 (S₊∙ 3)
G = π'Gr 22 (S₊∙ 3)
B = π'Gr 23 (S₊∙ 5)
E = suspMapπ'Hom {A = S₊∙ 2} 21
c = π'-comm 20 {A = S₊∙ 3}
module Bits = Torsion X c 4 using (group)
Chart = GroupEquiv Line Bits.group

module At (h : L.James) (j : S₊∙ 2 →∙ π'LES.fib h)
  (tri : (x : typ (S₊∙ 2)) → fst (fst j x) ≡ fst (toSuspPointed (S₊∙ 2)) x)
  (connected : isConnected 4 (typ (π'LES.fib j))) (acyclic : Mod 2 (π'LES.fib j) 22)
  (hopf : GroupEquiv X (π'Gr 21 (S₊∙ 2))) where
  module A = OrderedEHP.At h 19
  module Via = A.Via hopf
  module M = Via.With j tri using (divide; i; read)
  q = Via.q
  H = L.H h 21
  ShortAxis = T.∥ Σ[ e ∈ Chart ] isInKer q (fst (fst (fst e) Short.a)) ∥₁
  Long = T.∥ Σ[ x ∈ fst Bits.group ] (¬ Period 2 X (fst x)) × isInKer q (fst x) ∥₁

  private
    module K = BinaryEHPKernel.At.On (S₊∙ 2) (S₊∙ 4) h j tri 20 using (module With)
    module C = LoopCancellation.For (π'LES.fib j) connected 19 acyclic using (cancel)
    square = M.divide connected acyclic
    eight : Divides 8 M.i
    eight = TorsionLifts.combine M.i 2 4 square (TorsionLifts.combine M.i 2 2 square square)

    powers : (k r : ℕ) → Inverse (suc (2 · k)) (2 ^ r)
    powers k zero = inverse _ 1 1 0 refl
    powers k (suc r) = compose (two k) (powers k r)

  module From (small : (y : fst A.G) → Period 2 B (fst A.H y))
    (v : fst B) (order : Period 8 B v) (large : ¬ Period 4 B v)
    (reduced : (x : fst X) → Period 8 X x → Period 4 X x) where
    private
      abstract
        nonzero : ¬ Period 2 A.D (fst A.δ v)
        nonzero e = large (multiply B v 2 2 ∙ T.rec (S.squash₂ _ _) (λ { (w , t) →
          cong (pos 2 ℤ[ B ]·_) (sym t) ∙ small w })
          (A.kernel _ (homPresℤ· A.δ v (pos 2) ∙ e)))
    abstract
      long : Long
      long = T.map (λ { (x , t , r) → (x , reduced x t) ,
        (λ z → nonzero (cong (pos 2 ℤ[ A.D ]·_) (sym r) ∙ send {n = 2} M.i x z)) ,
        sym (M.read x) ∙ cong (fst A.p) r ∙ A.boundary v })
        (TorsionLifts.lift M.i 8 eight (fst A.δ v) (send {n = 8} A.δ v order))

  module Given (vanish : (x : fst X) → isInKer q x) (red : Reduced 8 B) where
    private module Odd = ReducedOddPeriod.On B 4 red
    private
      abstract
        off : (x : fst (π'Gr 21 (S₊∙ 2))) → isInKer E x
        off x = cong (fst E) (sym (secEq (fst hopf) x)) ∙ vanish (invEq (fst hopf) x)
      module Bound (k : ℕ) (u : (x : fst B) → Period (suc (2 · k)) B (pos 8 ℤ[ B ]· x)) where
        bound : (x : fst B) → Period (8 · suc (2 · k)) B x
        bound x = multiply B x 8 _ ∙ BinaryExponent.commute B 8 _ x ∙ u x
        module V = K.With C.cancel 3 k bound using (descend)
        abstract
          inject : (x : fst G) → isInKer H x → (r : ℕ) → Period (2 ^ r) G x → x ≡ 1π' 23
          inject x t r w = T.rec (S.squash₂ _ _) (λ { (v , e) → sym e ∙ off v })
            (V.descend r (powers k r) x t T.∣ 1π' 22 , pres1 (snd E) ∙ sym w ∣₁)
    abstract
      mono : T.∥ Odd.Finite ∥₁ →
        ((x : fst G) → T.∥ Σ[ r ∈ ℕ ] Period (2 ^ r) G x ∥₁) → isInjective H
      mono bound binary x t = T.rec2 (S.squash₂ _ _) (λ { (k , u) (r , w) →
        Bound.inject k u x t r w }) (Odd.odd bound) (binary x)
