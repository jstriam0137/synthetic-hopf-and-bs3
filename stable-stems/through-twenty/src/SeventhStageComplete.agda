{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhStageComplete where

-- The two-letter stage on S⁶ has no 3-torsion in degree 22.

open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S

private module SeventhStageTernary where
  -- Ternary classes at the two-letter stage on S⁶ lift to π₂₁(S⁵).
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (inverse; module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import PrimaryHeight using (cancel)
  open import RelativeMultiple using (Killed)
  open import SixthRimCover using (F; V; twenty; twenty-one)
  open import SixthRimProjection using (module L; module D; module M; module Column; one)
  open import SixthRimNext using (twenty-two)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  import SixthRimProjection as Rim
  import CoprimeComparison
  import Cubical.Algebra.Group.Properties
  open IsGroupHom
  module P = Column 19 using (A; E; p; r)
  module Q = Column 20
  X = π'Gr 20 (S₊∙ 5)
  Z = π'Gr 21 M.stage
  E = suspMapπ'Hom {A = S₊∙ 5} 20
  d = M.Q.B→fib 20

  module At (five : isContr (π' 22 (S₊∙ 17))) (zero : isContr (π' 12 (S₊∙ 7)))
      (nine : Killed 2 (π'Gr 8 (S₊∙ 5))) (ten : Killed 2 (π'Gr 9 (S₊∙ 5)))
      (thirteen : Killed 2 (π'Gr 12 (S₊∙ 7))) (six : Killed 2 (π'Gr 22 (S₊∙ 17)))
      (onto : isSurjective P.E)
      (cover : (y : fst Q.B) → isInIm Q.E (pos 56 ℤ[ Q.B ]· y))
      (h : L.James) (hit : isInIm (L.H h 9) (pos 2 ℤ[ D.B ]· one)) where
    module A = Rim.On h zero hit 19
    module B = Rim.On h zero hit 20
    H = L.H h 20
    private
      module G = GroupStr (snd Q.A)
      module U = GroupStr (snd Q.B)
      module Z' = GroupStr (snd Z)
      module T' = Torsion Z (π'-comm 20 {A = M.stage}) 112 using (scale)

      abstract
        first : (x : fst Z) → Period 4 V (fst d x)
        first x = multiply V _ 2 2 ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
          cong (pos 2 ℤ[ V ]·_) (sym t) ∙ send {n = 2} P.r v (A.kernel v (onto v)
            (cong (fst (L.H h 19)) (cong (fst P.p) t ∙ homPresℤ· P.p (fst d x) (pos 2)
              ∙ cong (pos 2 ℤ[ P.A ]·_) (M.Q.Im-B→fib⊂Ker-fib→A 20 (fst d x) T.∣ x , refl ∣₁)
              ∙ rUnitℤ· P.A (pos 2)) ∙ pres1 (snd (L.H h 19)))) })
            (twenty-one five zero nine (fst d x))

        factor : (x : fst Q.A) → isInKer Q.j x → isInIm Q.w (pos 8 ℤ[ Q.A ]· x)
        factor x e = T.rec T.squash₁ (λ { (u , t) → T.map
          (λ { (v , p) → v , cong (fst Q.p) p ∙ homPresℤ· Q.p u (pos 8)
            ∙ cong (pos 8 ℤ[ Q.A ]·_) t }) (twenty-two six thirteen ten u) })
          (M.Q.Ker-A→B⊂Im-fib→A 21 x e)

        bound : (x : fst Q.A) → isInKer Q.j x → isInKer H x → Period 896 Q.A x
        bound x p e = multiply Q.A x 112 8 ∙ T.rec (S.squash₂ _ _) (λ { (v , t) →
          cong (pos 112 ℤ[ Q.A ]·_) (sym t) ∙ send {n = 112} Q.w v
            (multiply Q.B v 2 56 ∙ B.kernel _ (cover v)
              (homPresℤ· B.p₂ v (pos 56) ∙ cong (pos 56 ℤ[ Q.B ]·_)
                (cong (fst H) t ∙ homPresℤ· H x (pos 8)
                ∙ cong (pos 8 ℤ[ Q.B ]·_) e ∙ rUnitℤ· Q.B (pos 8)) ∙ rUnitℤ· Q.B (pos 56))) }) (factor x p)

        adjust : (x : fst Q.A) → T.∥ Σ[ v ∈ fst Q.A ] Σ[ t ∈ isInKer H v ]
          fst Q.j v ≡ fst T'.scale (fst Q.j x) ∥₁
        adjust x = T.map (λ { (y , p) → (pos 112 ℤ[ Q.A ]· x G.· G.inv (fst Q.w y)) ,
          (pres· (snd H) _ _ ∙ cong₂ U._·_ (homPresℤ· H x (pos 112) ∙ multiply Q.B (fst H x) 2 56)
            (presinv (snd H) _ ∙ cong U.inv p) ∙ U.·InvR _) ,
          (pres· (snd Q.j) _ _ ∙ cong₂ Z'._·_ (homPresℤ· Q.j x (pos 112))
            (presinv (snd Q.j) _ ∙ cong Z'.inv (Q.vanishes y)
              ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g Z) ∙ Z'.·IdR _) })
          (B.image _ (cover (fst H x)))

    module Exact (exact : (x : fst Q.A) → isInKer H x → isInIm E x)
        (kernel : (x : fst X) → isInKer E x → Period 2 X x)
        (lower : (x : fst X) → Period 3 X x → x ≡ 1π' 21) where
      private
        abstract
          small : (v : fst Q.A) → isInKer H v → Period 3 Q.A v → v ≡ 1π' 22
          small v t e = T.rec (S.squash₂ _ _) (λ { (u , p) → cancel {Q.A} 3 2 (inverse 3 2 2 1 refl) v e
            (cong (pos 2 ℤ[ Q.A ]·_) (sym p) ∙ send {n = 2} E u
              (lower _ (homPresℤ· (Torsion.scale X (π'-comm 19 {A = S₊∙ 5}) 3) u (pos 2)
               ∙ kernel _ (homPresℤ· E u (pos 3) ∙ cong (pos 3 ℤ[ Q.A ]·_) p ∙ e)))) }) (exact v t)

          push : (v : fst Q.A) → isInKer H v → Period 3 Z (fst Q.j v) → isInKer Q.j v
          push v t e = cancel {Z} 3 896 (inverse 3 896 2 597 refl) _ e
            (send {n = 896} Q.j v (small _ (homPresℤ· H v (pos 896)
              ∙ cong (pos 896 ℤ[ Q.B ]·_) t ∙ rUnitℤ· Q.B (pos 896))
              (homPresℤ· (Torsion.scale Q.A (π'-comm 20 {A = S₊∙ 6}) 3) v (pos 896)
                ∙ bound _ (homPresℤ· Q.j v (pos 3) ∙ e)
                  (homPresℤ· H v (pos 3) ∙ cong (pos 3 ℤ[ Q.B ]·_) t ∙ rUnitℤ· Q.B (pos 3)))))

          axis : (x : fst Q.A) → Period 3 Z (fst Q.j x) → isInKer Q.j x
          axis x t = cancel {Z} 3 112 (inverse 3 112 1 37 refl) _ t
            (T.rec (S.squash₂ _ _) (λ { (v , p , q) → sym q
              ∙ push v p (subst (Period 3 Z) (sym q) (send {n = 3} T'.scale _ t)) }) (adjust x))

      abstract
        vanishes : (x : fst Z) → Period 3 Z x → x ≡ 1π' 22
        vanishes x t = T.rec (S.squash₂ _ _) (λ { (v , p) → sym p
          ∙ axis v (subst (Period 3 Z) (sym p) t) }) (M.Q.Ker-B→fib⊂Im-A→B 20 x
            (cancel {V} 3 4 (inverse 3 4 1 1 refl) _ (send {n = 3} d x t) (first x)))

open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import StableStems.Vanishing using (fifth-stem)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (nine-five; ten-five; thirteen-seven)
open import MarkedSixth using (sixth-stem)
open import ChosenCharts using (module All)
open import RimProjection using (complete)
open import SeventhJamesInputs using (cover)
open import TenthSuspensions using (onto-ten)
open SeventhStageTernary using (module At; Z; X; E)
open import ThreeByThree using (send; Period)
open import TwelfthStable using (nonzero)
import TwelfthUpperCharts
import WordTransfer
import WordTestTen
import SixJames
import SixthExtendedGap
import SixteenFifth

private
  module A = All complete using (twenty-two-eleven)
  abstract
    lift-eleven : SixthExtendedGap.Cover
    lift-eleven = cover A.twenty-two-eleven (WordTransfer.On.By.transfer 6 9
      (WordTestTen.general 9 (inverse 9 2 5 1 refl)))

  module By (h : SixJames.James) (p : SixJames.Agreement h) where
    module V = SixthExtendedGap.On h p using (module Exact₂₁; twice)
    module J = At (fifth-stem 10) (fifth-stem 0)
      (Chart.period 1 _ nine-five) (Chart.period 1 _ ten-five)
      (Chart.period 1 _ thirteen-seven) (Chart.period 1 _ (sixth-stem 9))
      onto-ten lift-eleven h V.twice using (module Exact)

    abstract
      kernel : (x : fst X) → isInKer E x → Period 2 X x
      kernel x t = T.rec (S.squash₂ _ _) (λ { (v , q) →
        subst (Period 2 X) q (send {n = 2} V.Exact₂₁.boundary v
          (Chart.period 1 _ (TwelfthUpperCharts.At.eleven nonzero) v)) }) (V.Exact₂₁.previous x t)

    module Result = J.Exact V.Exact₂₁.exact kernel SixteenFifth.vanishes

abstract
  vanishes : (x : fst Z) → Period 3 Z x → x ≡ 1π' 22
  vanishes x t = T.rec (S.squash₂ _ _) (λ { (h , p) → By.Result.vanishes h p x t })
    SixJames.extension
