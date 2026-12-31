{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSeventh where

-- The two-letter stage covers all ternary classes on S⁷ in degree 23.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; GroupIso→GroupEquiv; invGroupIso)
open import StemSeven.JamesStage using () renaming (module Six to M)
open import StemSeven.TorsionTransfer using (inverse)
open import SevenFibreHopf using (module Adj)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (along)
open import RelativeMultiple using (Killed)
open import PrimaryHeight using (cancel)
open import SeventhCubicInvariant using (James; Agreement; exists)
open import SeventhCubicFibre using (Over)
import TorsionLifts as D
import SeventhCubicFibre as Bridge

module V = M.InDegree 21
G = π'Gr 22 (S₊∙ 7)

private
  module Given (low : Killed 2 (π'Gr 22 (S₊∙ 19))) (high : Killed 2 (π'Gr 23 (S₊∙ 19))) where
    private
      module A = Adj (S₊∙ 18)
      G' = π'Gr 21 (Ω (S₊∙ 7))
      H = π'Gr 21 (Ω (S₊∙ 19))
      w = inverse 3 2 2 1 refl
      d = GroupIso→GroupHom (invGroupIso V.adj)

      module On (h : James) (a : Agreement h) (s : Over h) (e : Bridge.On.Base h a s) where
        module B = Bridge.On.By h a s e
        module Q = B.F
        p = Q.fib→A 21
        r = Q.A→B 21
        j = π'∘∙Hom 21 B.j
        module L = D.Bound (Q.B→fib 21) p (Q.Ker-fib→A⊂Im-B→fib 21)
          3 1 2 w (along 2 (GroupIso→GroupEquiv (invGroupIso (A.adj 22))) high)

        abstract
          vanishes : (y : fst G') → Period 3 G' y → isInKer r y
          vanishes y u = cancel {H} 3 2 w _ (send {n = 3} r y u)
            (along 2 (GroupIso→GroupEquiv (invGroupIso (A.adj 21))) low _)

          lifts : (x : fst G) → Period 3 G x → D.Lift 3 V.realize x
          lifts x t = T.rec T.squash₁ (λ { (v , q , r') →
            T.map (λ { (z , u , k) → z , u ,
              cong (Iso.fun (fst V.adj)) (sym (B.same 21 z) ∙ cong (fst p) k ∙ r') ∙ Iso.sec (fst V.adj) x })
              (D.lift j 3 (B.J.divides-full 18 5 refl) v q) })
            (L.raise (fst d x) (send {n = 3} d x t)
              (Q.Ker-A→B⊂Im-fib→A 21 _ (vanishes _ (send {n = 3} d x t))))

    abstract
      lift-three : (x : fst G) → Period 3 G x → D.Lift 3 V.realize x
      lift-three x t = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
        (λ { (s , e) → On.lifts h a s e x t }) (Bridge.On.marked h a) }) exists

open import Cubical.Homotopy.Group.Base using (1π')
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
import Cubical.HITs.SetTruncation as ST
import SeventhStageComplete as Stage

private
  module Cover = Given (λ _ → isContr→isProp (fourth-stem 13) _ _)
    (λ _ → isContr→isProp (fifth-stem 12) _ _)

abstract
  vanishes : (x : fst G) → Period 3 G x → x ≡ 1π' 23
  vanishes x p = T.rec (ST.squash₂ _ _) (λ { (v , t , r) → sym r
    ∙ cong (fst V.realize) (Stage.vanishes v t) ∙ IsGroupHom.pres1 (snd V.realize) })
    (Cover.lift-three x p)
