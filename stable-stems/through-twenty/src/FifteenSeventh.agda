{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSeventh where

-- Double suspension π₂₀(S⁵) → π₂₂(S⁷) carries the marked
-- order-three subgroup isomorphically to the full 3-primary subgroup.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import MultipleLift using (Divides)

private module SeventhJamesEntrance where
  -- For S⁵ → ΩJ₂(S⁶) use the projected rim to split off
  -- the second James invariant. Every fourth multiple lifts.
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period; Reflects)
  open import PrimaryHeight using (cancel)
  open import RelativeMultiple using (Killed)
  open import SixthRimCover using (F; V; twenty; twenty-one)
  open import SixthRimProjection using (module L; module D; module M; module Column; one)
  open import SeventhJamesStep using (module A)
  import SixthRimProjection as Rim
  import CoprimeComparison
  import Cubical.Algebra.Group.Properties
  open IsGroupHom
  module P = Column 18 using (A; B; p; r)
  module Q = Column 19
  X = π'Gr 19 (S₊∙ 5)
  Z = π'Gr 20 M.stage
  Y = π'Gr 19 F

  module At (four : isContr (π' 21 (S₊∙ 17))) (nine : Killed 2 P.B)
      (earlier : Reflects 3 A.first) where
    private
      d = M.Q.B→fib 19
      abstract
        small : Killed 2 Y
        small x = T.rec (S.squash₂ _ _) (λ { (v , t) →
          subst (Period 2 Y) t (send {n = 2} P.r v (nine v)) }) (twenty four x)

        first : (x : fst A.D) → isInKer A.low x → Period 2 P.A (fst A.first x)
        first x e = T.rec (S.squash₂ _ _) (λ { (v , t) →
          subst (Period 2 P.A) t (send {n = 2} P.p v (small v)) })
          (M.Q.Ker-A→B⊂Im-fib→A 19 _ e)

        second : (x : fst Z) → isInIm Q.j (pos 2 ℤ[ Z ]· x)
        second x = M.Q.Ker-B→fib⊂Im-A→B 19 _ (homPresℤ· d x (pos 2) ∙ small _)

    abstract
      detect : Reflects 3 A.low
      detect x t e = earlier x t (cancel {P.A} 3 2 (inverse 3 2 2 1 refl) _
        (send {n = 3} A.first x t) (first x e))

    module With (five : isContr (π' 22 (S₊∙ 17))) (zero : isContr (π' 12 (S₊∙ 7)))
        (low : Killed 2 (π'Gr 8 (S₊∙ 5))) (cover : isSurjective Q.E)
        (h : L.James) (hit : isInIm (L.H h 9) (pos 2 ℤ[ D.B ]· one))
        (susp : (x : fst X) → isInKer A.next x → Period 112 X x) where
      module R = Rim.On h zero hit 19 using (image; kernel)
      H = L.H h 19
      module T₀ = CoprimeComparison.Along 3 (π'-comm 18 {A = S₊∙ 5}) A.high
        using (kernel; saturated; square)
      private
        module G = GroupStr (snd Q.A)
        module U = GroupStr (snd Q.B)
        module B = GroupStr (snd Z)
        abstract
          factor : (x : fst Q.A) → isInKer Q.j x → isInIm Q.w (pos 2 ℤ[ Q.A ]· x)
          factor x e = T.rec T.squash₁ (λ { (u , t) → T.map
            (λ { (v , p) → v , cong (fst Q.p) p ∙ homPresℤ· Q.p u (pos 2)
              ∙ cong (pos 2 ℤ[ Q.A ]·_) t }) (twenty-one five zero low u) })
            (M.Q.Ker-A→B⊂Im-fib→A 20 x e)

          bound : (x : fst Q.A) → isInKer Q.j x → isInKer H x → Period 4 Q.A x
          bound x p e = multiply Q.A x 2 2 ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
            cong (pos 2 ℤ[ Q.A ]·_) (sym t) ∙ send {n = 2} Q.w v
              (R.kernel v (cover v) (cong (fst H) t ∙ homPresℤ· H x (pos 2)
                ∙ cong (pos 2 ℤ[ Q.B ]·_) e ∙ rUnitℤ· Q.B (pos 2))) }) (factor x p)

      module Exact (annihilate : (x : fst X) → isInKer H (fst A.next x))
          (exact : (x : fst Q.A) → isInKer H x → isInIm A.next x) where
        abstract
          kernel : (x : fst X) → isInKer A.high x → Period 448 X x
          kernel x p = multiply X x 112 4 ∙ susp _
            (homPresℤ· A.next x (pos 4) ∙ bound _ p (annihilate x))

          image : (x : fst Z) → isInIm A.high (pos 4 ℤ[ Z ]· x)
          image x = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁
            (λ { (u , p) → adjust v u t p }) (R.image (fst H v) (cover _)) }) (second x)
            where
            adjust : (v : fst Q.A) (u : fst Q.B) → fst Q.j v ≡ pos 2 ℤ[ Z ]· x →
              fst H (fst Q.w u) ≡ pos 2 ℤ[ Q.B ]· fst H v → isInIm A.high (pos 4 ℤ[ Z ]· x)
            adjust v u t p = T.map (λ { (a , s) → a , cong (fst Q.j) s
              ∙ pres· (snd Q.j) _ _ ∙ cong₂ B._·_
                (homPresℤ· Q.j v (pos 2) ∙ cong (pos 2 ℤ[ Z ]·_) t ∙ sym (multiply Z x 2 2))
                (presinv (snd Q.j) _ ∙ cong B.inv (Q.vanishes u)
                  ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g Z) ∙ B.·IdR _ })
              (exact ((pos 2 ℤ[ Q.A ]· v) G.· G.inv (fst Q.w u))
                (pres· (snd H) _ _ ∙ cong₂ U._·_ (homPresℤ· H v (pos 2))
                  (presinv (snd H) _ ∙ cong U.inv p) ∙ U.·InvR _))

          square : Divides 3 A.high
          square = T₀.square (T₀.kernel 448 (inverse 448 3 299 2 refl) kernel)
            (T₀.saturated 4 1 1 refl image)

open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (nine-five)
open import PrimeTransfer using (Reduced; module Along)
open import ChosenCharts using (C; module All)
open import ElevenThreePrimary using (Root; roots)
open import ThirdCubicInvariant using (James; Agreement)
open import RimProjection using (complete)
open import SeventhJamesStep using (module A; module Lost)
open import SeventhJamesInputs using (cover; nine)
open import TenthSuspensions using (onto-ten)
import WordTransfer
import WordTestTen
import SixJames
import FifthFourteenKernel
import SixthExtendedGap

import FourteenFifthComplete as F
import FifteenFifth as X

G = π'Gr 21 (S₊∙ 7)
comm = π'-comm 20 {A = S₊∙ 7}
module Primary = Torsion G comm 3
E² = A.step

private
  module U = All complete using (nine; twenty-two-eleven)
  module K = SeventhJamesEntrance.At (fourth-stem 11) (nine (U.nine 0)) FifthFourteenKernel.injective
    using (module With; detect)

  abstract
    lift-eleven : SixthExtendedGap.Cover
    lift-eleven = cover U.twenty-two-eleven (WordTransfer.On.By.transfer 6 9
      (WordTestTen.general 9 (inverse 9 2 5 1 refl)))

  module At (h : SixJames.James) (p : SixJames.Agreement h) where
    module V = SixthExtendedGap.On h p using (module Exact; module Given; module Map; twice)
    module W = K.With (fifth-stem 10) (fifth-stem 0) (Chart.period 1 _ nine-five)
      onto-ten h V.twice (V.Given.kernel (fifth-stem 0) lift-eleven) using (module Exact)
    module B = W.Exact V.Map.annihilate V.Exact.exact

  module From (w : Root) = Lost (F.Mark.value w) (F.Mark.period w) (F.Mark.nonzero w)
    (F.Mark.outgoing w) K.detect

abstract
  entrance : Divides 3 A.high
  entrance x y p = T.rec T.squash₁ (λ { (h , a) → At.B.square h a x y p }) SixJames.extension

  square : Divides 3 E²
  square x y p = T.rec T.squash₁
    (λ w → From.square w (third-stem 12) (fourth-stem 11) entrance x y p) roots

private module P = Along 3 X.comm comm E² square X.reduced using (equivalence; target)

reduced : Reduced 3 G
reduced = P.target

equivalence : GroupEquiv X.Primary.group Primary.group
equivalence = P.equivalence

chart : T.∥ GroupEquiv (C 3) Primary.group ∥₁
chart = T.map (λ e → compGroupEquiv e equivalence) X.chart

module Mark (w : Root) (h : James) (a : Agreement h) where
  module U₀ = X.Mark w h a using (generator; marked; one)
  generator = fst E² U₀.generator
  marked : GroupEquiv (C 3) Primary.group
  marked = compGroupEquiv U₀.marked equivalence
  abstract
    one : fst (fst (fst marked) (1 , tt)) ≡ generator
    one = cong (fst E²) U₀.one
