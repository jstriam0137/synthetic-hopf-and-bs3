{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyNinthTernary where

-- The octonionic splitting resolves the two-letter stage on S⁸.
-- The 24-cell comparison then transfers the marked ternary line.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import MultipleLift using (Divides)

private module TwentyNinthRim where
  -- The additional π₂₈(S¹⁵) coordinate disappears in the two-letter
  -- stage. Its projected rim has octonionic coordinate ±2, and the
  -- relative group contributes only another factor of two.

  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import RelativeMultiple using (Killed)
  open import EighthRimGap using (module R; F; twice)
  import CoprimeComparison
  open R using (module M)
  open IsGroupHom

  X = π'Gr 26 (S₊∙ 7)
  A = π'Gr 27 (S₊∙ 8)
  B = π'Gr 27 (S₊∙ 15)
  Z = π'Gr 27 M.stage
  E = suspMapπ'Hom {A = S₊∙ 7} 26
  j = M.Q.A→B 27
  f = compGroupHom E j
  p = M.Q.fib→A 27
  r = π'∘∙Hom 27 M.rim
  w = compGroupHom r p

  module On (column : GroupHom B A) (agree : (x : fst B) → fst w x ≡ fst column x) where
    abstract
      killed : (x : fst B) → isInKer j (fst column x)
      killed x = M.Q.Im-fib→A⊂Ker-A→B 27 _ T.∣ fst r x , agree x ∣₁

    module At (previous : Killed 1 (π'Gr 26 F)) (top : Killed 2 (π'Gr 28 (S₊∙ 23)))
        (mono : isInjective E)
        (kernel : (x : fst B) → isInIm E (fst column x) → Period 2 B x)
        (image : (x : fst A) → isInIm f (pos 2 ℤ[ Z ]· fst j x)) where
      private
        module P = CoprimeComparison.Along 3 (π'-comm 25 {A = S₊∙ 7}) f
        module V = GroupStr (snd (π'Gr 26 F))

        abstract
          bound : (x : fst X) → isInKer f x → Period 4 X x
          bound x k = mono _ (homPresℤ· E x (pos 4) ∙ multiply A (fst E x) 2 2
            ∙ T.rec (S.squash₂ _ _) (λ { (v , t) → T.rec (S.squash₂ _ _) (λ { (b , e) →
                let a = sym (agree b) ∙ cong (fst p) e ∙ homPresℤ· p v (pos 2)
                        ∙ cong (pos 2 ℤ[ A ]·_) t
                in cong (pos 2 ℤ[ A ]·_) (sym a) ∙ send {n = 2} column b
                  (kernel b T.∣ pos 2 ℤ[ X ]· x , homPresℤ· E x (pos 2) ∙ sym a ∣₁) })
                (twice top v) }) (M.Q.Ker-A→B⊂Im-fib→A 27 _ k))

          onto : (y : fst Z) → isInIm f (pos 2 ℤ[ Z ]· y)
          onto y = T.rec T.squash₁ (λ { (x , e) → subst (λ u → isInIm f (pos 2 ℤ[ Z ]· u)) e (image x) })
            (M.Q.Ker-B→fib⊂Im-A→B 26 y (sym (V.·IdR _) ∙ previous _))

      abstract
        square : Divides 3 f
        square = P.square (P.kernel 4 (inverse 4 3 3 2 refl) bound) (P.saturated 2 2 1 refl onto)

open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import MarkedSixth using (sixth-stem)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import ChosenCharts using (C)
open import PrimeTransfer using (module Along)
import JamesColumnRange
import JamesColumnStep
import NinthColumn as Column
import EighthRimGap
import TwelfthStable
import FourteenParity
import OctonionicSignedColumn
import TwentySeventhTernary as Lower

module A₀ = JamesColumnStep.At 6 25 using (step)
E² = A₀.step

G = π'Gr 28 (S₊∙ 9)
comm = π'-comm 27 {A = S₊∙ 9}
module Primary = Torsion G comm 3

private
  module Transfer = JamesColumnRange.At.On 6 25 Column.j Column.comparison Column.agrees
    (isConnectedFunSubtr 30 1 _ Column.connected) using (transfer)
  module A = OctonionicSignedColumn.At 26 using (module P; module Via; mono)
  module J = TwentyNinthRim.On A.P.attaching A.P.agrees using (module At; killed)
  module Read = A.Via FourteenParity.W.suspension-onto using (module R; kernel)
  module Project = Read.R.After TwentyNinthRim.j J.killed using (image)
  module Step = J.At (EighthRimGap.next (fifth-stem 16) (TwelfthStable.stable 1))
    (Chart.period 1 _ (sixth-stem 15)) A.mono Read.kernel Project.image using (square)

abstract
  square : Divides 3 E²
  square x y t = T.rec T.squash₁ (λ { (g , c) → Transfer.transfer g
    (isConnectedFunSubtr 30 2 _ c) 1 (inverse 1 3 1 2 refl)
    (λ _ _ → isContr→isProp (fourth-stem 18) _ _)
    (λ _ → isContr→isProp (fifth-stem 17) _ _) Step.square x y t }) Column.through

private module Through = Along 3 Lower.comm comm E² square Lower.reduced
open Through public using (equivalence; reduce) renaming (target to reduced)

chart : GroupEquiv (C 3) Primary.group
chart = compGroupEquiv Lower.chart equivalence

generator = fst E² Lower.generator

marked : fst (fst (fst chart) fone) ≡ generator
marked = cong (fst E²) Lower.marked

twenty-nine-nine : GroupEquiv (C 3) Primary.group
twenty-nine-nine = chart
