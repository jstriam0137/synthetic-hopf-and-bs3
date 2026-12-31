{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenThreeDescent where

-- The James kernel on π₁₇(S³) admits halves. The single other
-- coset is represented by ε₃ν₁₁² and dies stably.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import ThreeByThree using (send; Period)

private module FourteenEpsilonDeath where
  -- Any involution in the eleventh stable stem is killed on the
  -- right by ν. This applies to εν, without computing εν itself.
  open import Cubical.Foundations.Equiv using (secEq)
  open import Cubical.Data.Nat using (snotz)
  import Cubical.Data.Empty as Empty
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import SuspensionComposition using (iterate; module Post)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import StableStems.Vanishing using (fourth-stem)
  open import StemSeven.Cyclic120 using (module Chart)
  open import LowProducts using (ν; η)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import MuProduct using (Eleven; μη²; again)
  open import FourteenEpsilonAxis using (x; pre)
  import StemSeven.EtaPre as Pre
  import LowClassification as Low
  import MuClassification as M
  import MuProduct as Mu
  import ElevenTwoBound as Bound
  import ElevenTwoPrimary as Two
  open IsGroupHom
  open S using (∣_∣₂)

  from-three = iterate 16 2 13
  right = Pre.With.At.by (ν 18) (S₊∙ 13)

  private

    A₈ = ℤGroup/ 8

    abstract
      split : (u : Fin 8) → Period 2 A₈ u → (u ≡ (0 , tt)) ⊎ (u ≡ (4 , tt))
      split (0 , _) p = Sum.inl refl
      split (1 , _) p = Empty.rec (snotz (cong fst p))
      split (2 , _) p = Empty.rec (snotz (cong fst p))
      split (3 , _) p = Empty.rec (snotz (cong fst p))
      split (4 , _) p = Sum.inr refl
      split (5 , _) p = Empty.rec (snotz (cong fst p))
      split (6 , _) p = Empty.rec (snotz (cong fst p))
      split (7 , _) p = Empty.rec (snotz (cong fst p))
      split (8 , ())

      zero : (u : fst Mu.Ten) → isInKer right (fst again u)
      zero = S.elim (λ _ → S.isSetPathImplicit) λ g →
        let f = suspMap 21 g
            h = π'∘∙Hom 26 f in
        cong ∣_∣₂ (∘∙-assoc f (η 20) (ν 19))
          ∙ cong (fst h) (isContr→isProp (fourth-stem 17) ∣ η 20 ∘∙ ν 19 ∣₂ (1π' 27))
          ∙ pres1 (snd h)

      only : isInKer right μη²
      only = T.rec (S.squash₂ _ _) (λ c → cong (fst right) (Mu.μη²-computes c)
        ∙ zero (Mu.μη c)) M.exists

    module At (d : Two.Candidate) where
      module C = Bound.Detected.Complete Two.nonzero d Two.upper using (chart)
      e = C.chart
      f = GroupEquiv→GroupHom (invGroupEquiv e)

      abstract
        vanishes : (u : fst Bound.Small.group) → Period 2 Bound.Small.group u → isInKer right (fst u)
        vanishes u t = cong (fst right) (cong fst (sym (secEq (fst e) u)))
          ∙ choose (fst f u) (split (fst f u) (send {n = 2} f u t))
          where
          choose : (a : Fin 8) → (a ≡ (0 , tt)) ⊎ (a ≡ (4 , tt)) →
            isInKer right (fst (fst (fst e) a))
          choose a (Sum.inl p) = cong (fst right)
            (cong fst (cong (fst (fst e)) p ∙ pres1 (snd e))) ∙ pres1 (snd right)
          choose a (Sum.inr p) = cong (fst right)
            (cong fst (cong (fst (fst e)) p) ∙ Two.identity d) ∙ only

  abstract
    kills : (a : fst Eleven) → Period 2 Eleven a → isInKer right a
    kills a t = T.rec (S.squash₂ _ _) (λ d → At.vanishes d
      (a , multiply Eleven a 4 2 ∙ cong (pos 4 ℤ[ Eleven ]·_) t ∙ rUnitℤ· Eleven (pos 4))
      (kerGroup≡ Bound.Small.scale t)) Two.exists

  private
    first = Pre.With.At.by (ν 5) (S₊∙ 3)
    low = Pre.With.At.by (ν 8) (S₊∙ 3)
    rise = iterate 13 2 10
    step = iterate 16 2 10

    abstract
      associate : (z : fst Low.A₃) → fst pre z ≡ fst low (fst first z)
      associate = S.elim (λ _ → S.isSetPathImplicit) λ f → cong ∣_∣₂
        (cong (f ∘∙_) (suspend-composite-at 12 15 (ν 5) (ν 8))
          ∙ sym (∘∙-assoc f (ν 6) (ν 9)))

      natural : (w : π' 14 (S₊∙ 3)) → fst step (fst low w) ≡ fst right (fst rise w)
      natural = S.elim (λ _ → S.isSetPathImplicit) λ g →
        Post.natural 16 13 2 g 10 ∣ ν 9 ∣₂

      death : isInKer step x
      death = cong (fst step) (associate Low.generator) ∙ natural (fst first Low.generator)
        ∙ kills (fst rise (fst first Low.generator)) (send {n = 2} rise (fst first Low.generator) (send {n = 2} first Low.generator
            (Chart.period 1 Low.A₃ Low.eleven-three Low.generator)))

  abstract
    killed : isInKer from-three x
    killed = cong (fst (iterate 26 12 3)) death ∙ pres1 (snd (iterate 26 12 3))

open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThirdJamesMark using (module L)
open import FourteenEpsilonAxis using (x; y; G; A; james)
open FourteenEpsilonDeath using (from-three; killed)
open import StemSeven.RimRunJames using (extension)
import FourteenFirstSuspension as First
import FourteenJamesLine
import JamesTest
import HalvingBoundary
open IsGroupHom
open S using (∣_∣₂)

private
  module X = GroupStr (snd G)
  module Y = GroupStr (snd A)
  module Z = GroupStr (snd (π'Gr 29 (S₊∙ 16)))
  Even : fst G → Type₀
  Even v = T.∥ Σ[ u ∈ fst G ] pos 2 ℤ[ G ]· u ≡ v ∥₁

module At (h : JamesTest.James) (p : JamesTest.Agreement h) where
  private module J = FourteenJamesLine.At h p using (module D; module F; H; K; cases; halves; trivial)
  module F = J.F

  private
    module M = L.Source 15 using (adj; down; up)
    module B = L.Target 15
    W = π'Gr 15 F.fib
    d = J.D.B→fib 14
    r = J.D.fib→A 14
    f = compGroupHom (F.fib→A 15) M.up

    abstract
      closed : (w : π' 15 J.D.fib) → Period 2 J.K (fst r w) → isInKer r w
      closed w _ = J.trivial w

      triangle : (a : π' 16 (S₊∙ 2)) → fst First.E a ≡ fst f (fst (J.D.A→B 15) a)
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong ∣_∣₂ (bot□ {A = S₊∙ 2} 15 u)
          ∙ cong (fst M.up) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      kills : (v : fst W) → isInKer d v → isInKer f v
      kills v t = T.rec (X.is-set _ _) (λ { (a , e) →
        cong (fst f) (sym e) ∙ sym (triangle a) ∙ First.zero a })
        (J.D.Ker-B→fib⊂Im-A→B 14 v t)

    module Halves = HalvingBoundary.Along d r (J.D.Ker-fib→A⊂Im-B→fib 14)
      (J.D.Im-B→fib⊂Ker-fib→A 14) closed J.halves f kills using (divides)

  abstract
    kernel : (v : fst G) → isInKer J.H v → Even v
    kernel v t = T.rec T.squash₁ (λ { (w , e) → T.map
      (λ { (a , q) → fst f a , q ∙ cong (fst M.up) e ∙ Iso.sec (fst M.adj) v })
      (Halves.divides w) })
      (F.Ker-A→B⊂Im-fib→A 15 (fst M.down v)
        (isoFunInjective (fst B.adj) _ _ (t ∙ sym (pres1 (snd B.up)))))

    split : (v : fst G) → T.∥ Even v ⊎ Even (v X.· X.inv x) ∥₁
    split v = T.map (Sum.map (kernel v) (λ t → kernel (v X.· X.inv x)
      (pres· (snd J.H) v (X.inv x) ∙ cong₂ Y._·_ (t ∙ sym (james h p)) (presinv (snd J.H) x)
        ∙ Y.·InvR _))) (J.cases v)

abstract
  split : (v : fst G) → T.∥ Even v ⊎ Even (v X.· X.inv x) ∥₁
  split v = T.rec T.squash₁ (λ { (h , p) → At.split h p v }) extension

  doubles : (v : fst G) → T.∥ Σ[ u ∈ fst G ]
    pos 2 ℤ[ π'Gr 29 (S₊∙ 16) ]· fst from-three u ≡ fst from-three v ∥₁
  doubles v = T.rec T.squash₁ (Sum.rec (lifted v refl) (lifted (v X.· X.inv x)
    (pres· (snd from-three) v (X.inv x) ∙ cong (fst from-three v Z.·_)
      (presinv (snd from-three) x ∙ cong Z.inv killed ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g (π'Gr 29 (S₊∙ 16)))
      ∙ Z.·IdR _))) (split v)
    where
    lifted : (z : fst G) → fst from-three z ≡ fst from-three v → Even z → T.∥ Σ[ u ∈ fst G ] pos 2 ℤ[ π'Gr 29 (S₊∙ 16) ]· fst from-three u ≡ fst from-three v ∥₁
    lifted z e = T.map (λ { (u , a) → u , sym (homPresℤ· from-three u (pos 2)) ∙ cong (fst from-three) a ∙ e })
