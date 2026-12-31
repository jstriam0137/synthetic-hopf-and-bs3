{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSixTernary where

-- The two ternary factors of π₂₄(S⁶). The upper one is the
-- Hopf-invariant-two lift applied to the suspended α₁β₁ class.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

private module SixHopfSection where
  -- A unique class of Hopf invariant two on S⁶. Its right composite
  -- with any suspension splits the Hopf homomorphism after doubling.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc; snotz)
  open import Cubical.Data.Int using (abs)
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
  open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
  open import CriticalHopfParity using (module RankOneKernel)
  open import UnstableClient using (eleven-six)
  import JamesDifferential
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import SixHopfParity using (I₁₁; id₁₁; module L; module At)
  import StemSeven.EtaPre as Pre
  import SixJames
  open S using (∣_∣₂)

  open IsGroupHom

  private
    A = π'Gr 10 (S₊∙ 6)
    read = GroupEquiv→GroupHom eleven-six
    degree = GroupEquiv→GroupHom (invGroupEquiv (degree-basis 10))
    twice = pos 2 ℤ[ I₁₁ ]· id₁₁
    abstract
      two : fst degree twice ≡ pos 2
      two = homPresℤ· degree id₁₁ (pos 2)
        ∙ cong (pos 2 ℤ[ ℤGroup ]·_)
          (cong (fst degree) (sym (degree-basis-at-one 10)) ∙ retEq (fst (degree-basis 10)) (pos 1))

      mono : isInjective read
      mono x z = sym (retEq (fst eleven-six) x) ∙ cong (invEq (fst eleven-six))
        (z ∙ sym (pres1 (snd read))) ∙ retEq (fst eleven-six) _

  module Over (h : SixJames.James) (p : SixJames.Agreement h) where
    private
      initial = L.H h 9
      test = compGroupHom initial degree

      abstract
        detects : isInjective initial
        detects x z = T.rec (S.squash₂ _ _) (λ { (w , t) → mono x (RankOneKernel.On.reflect
          A read test (λ y a → cong (fst test) (mono y a) ∙ pres1 (snd test)) w
          (λ q → snotz (cong abs (sym two ∙ sym (cong (fst degree) t) ∙ q))) x
          (cong (fst degree) z ∙ pres1 (snd degree))) }) (At.twice h p)

    w = JamesDifferential.Mono.liftOnce initial detects twice (At.twice h p)

    module Degree (k : ℕ) where
      Y = π'Gr (suc k) (S₊∙ 11)
      G = π'Gr (suc k) (S₊∙ 6)
      H = L.H h k
      E = suspMapπ'Hom {A = S₊∙ 10} k
      private
        after : fst A → GroupHom Y G
        after = S.rec isSetGroupHom (π'∘∙Hom (suc k))
        module With (f : S₊∙ 11 →∙ S₊∙ 6) (q : fst initial ∣ f ∣₂ ≡ twice) where
          abstract
            suspended : (x : π' (suc k) (S₊∙ 10)) →
              fst H (fst (π'∘∙Hom (suc k) f) (fst E x)) ≡ pos 2 ℤ[ Y ]· fst E x
            suspended = S.elim (λ _ → S.isSetPathImplicit) λ u →
              let g = Pre.With.At.by u (S₊∙ 11)
              in L.Right.natural k 9 u h ∣ f ∣₂
                ∙ cong (fst g) q ∙ homPresℤ· g id₁₁ (pos 2)
                ∙ cong (pos 2 ℤ[ Y ]·_) (cong ∣_∣₂ (∘∙-idˡ (suspMap k u)))

        abstract
          transfer : (v : fst A) → fst initial v ≡ twice →
            (x : π' (suc k) (S₊∙ 10)) →
            fst H (fst (after v) (fst E x)) ≡ pos 2 ℤ[ Y ]· fst E x
          transfer = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → S.squash₂ _ _))
            With.suspended

      section = after (fst w)

      abstract
        doubles : (y : fst Y) → isInIm E y →
          fst H (fst section y) ≡ pos 2 ℤ[ Y ]· y
        doubles y = T.rec (S.squash₂ _ _) λ { (u , t) →
          cong (fst H) (cong (fst section) (sym t)) ∙ transfer (fst w) (snd w) u
            ∙ cong (pos 2 ℤ[ Y ]·_) t }

private module TorsionSequence where
  -- Split the p-torsion in an exact segment A → G → Y. It suffices
  -- to lift a chart on Y[p] and to bound the kernel at A by a
  -- multiple prime to p. This also covers a split surjection to Y[p].
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
  open import Cubical.Data.Nat using (ℕ; _·_)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StemSeven.TorsionTransfer using (Comm; Inverse; module Torsion; module At)
  open import ThreeByThree using (send; Period)
  import ProductLift
  open IsGroupHom

  module Split {A G Y D : Group₀} (a : Comm A) (c : Comm G) (d : Comm Y)
    (u : GroupHom A G) (f : GroupHom G Y)
    (kill : (x : fst A) → isInKer f (fst u x))
    (cover : (x : fst G) → isInKer f x → isInIm u x)
    (p k : ℕ) (inv : Inverse p k)
    (small : (x : fst A) → isInKer u x → Period k A x)
    (e : GroupEquiv D (Torsion.group Y d p))
    (s : GroupHom D (Torsion.group G c p))
    (reads : (i : fst D) → fst f (fst (fst s i)) ≡ fst (fst (fst e) i)) where
    module X = Torsion A a p
    module Z = Torsion G c p
    private
      module V = Torsion Y d p
      module U = At a c u p
      module K = U.Kernel k inv small
      inc : GroupHom Z.group G
      inc = fst , makeIsGroupHom (λ _ _ → refl)
      h = compGroupHom inc f

      abstract
        mono : isInjective (compGroupHom s h)
        mono i q = sym (retEq (fst e) i) ∙ cong (invEq (fst e))
          (kerGroup≡ V.scale (sym (reads i) ∙ q) ∙ sym (pres1 (snd e))) ∙ retEq (fst e) _

        image : (x : fst Z.group) → isInIm (compGroupHom s h) (fst h x)
        image (x , q) = let v = x₀ x q
          in T.∣ invEq (fst e) v , reads (invEq (fst e) v) ∙ cong fst (secEq (fst e) v) ∣₁
          where
          x₀ : (x : fst G) → Period p G x → fst V.group
          x₀ x q = fst f x , send {n = p} f x q

      module L = ProductLift.Split (λ i j → kerGroup≡ Z.scale (c (fst i) (fst j))) h s U.restriction
        mono K.injective (λ i → kill (fst i)) (λ x t → K.correct x (cover (fst x) t)) image

    chart : GroupEquiv (DirProd D X.group) Z.group
    chart = L.chart

    -- If r kills the quotient of Y by Y[p], then r times any lift
    -- is the sum of an element from A and an element killed by p.
    private
      module B = GroupStr (snd G)
      module C = GroupStr (snd Y)
    abstract
      exponent : (m r : ℕ) → ((y : fst Y) → Period (p · r) Y y) →
        ((x : fst A) → Period (m · p) A x) → (x : fst G) → Period ((m · p) · r) G x
      exponent m r high low x = multiply G x (m · p) r
        ∙ cong (pos (m · p) ℤ[ G ]·_) split
        ∙ pres· (snd (Torsion.scale G c (m · p))) z (fst v)
        ∙ cong₂ B._·_ short (multiply G (fst v) m p
          ∙ cong (pos m ℤ[ G ]·_) (snd v) ∙ rUnitℤ· G (pos m)) ∙ B.·IdL _
        where
        y : fst G
        y = pos r ℤ[ G ]· x
        q : fst V.group
        q = pos r ℤ[ Y ]· fst f x , sym (multiply Y (fst f x) p r) ∙ high (fst f x)
        v : fst Z.group
        v = fst s (invEq (fst e) q)
        z : fst G
        z = y B.· B.inv (fst v)
        split : y ≡ z B.· fst v
        split = sym (B.·IdR y) ∙ cong (y B.·_) (sym (B.·InvL (fst v))) ∙ B.·Assoc y _ _
        zero : isInKer f z
        zero = pres· (snd f) y _ ∙ cong₂ C._·_ (homPresℤ· f x (pos r))
          (presinv (snd f) (fst v) ∙ cong C.inv
            (reads (invEq (fst e) q) ∙ cong fst (secEq (fst e) q))) ∙ C.·InvR _
        short : Period (m · p) G z
        short = T.rec (B.is-set _ _) (λ { (w , t) → cong (pos (m · p) ℤ[ G ]·_) (sym t)
          ∙ send {n = m · p} u w (low w) }) (cover z zero)

open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.TwoValues using (module Cyclic)
open import SuspensionComposition using (iterate)
open import StemSeven.TorsionTransfer using (two; module Torsion; module At)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C; _⊕_)
open import EighteenSixExact using (A₅; A₆; Y; E₅; c₅; c₆; H; six; module On)
open import FourteenSevenEleven using (marked-eleven)
open import SixRestriction using (encode; u; one; letter)
open import GroupEquivalenceDescent using (equiv-set)
import EighteenFifthBound as B
import SixJames

import SelectedJamesPairs

import ThirteenOddSpheres as Odd
import AlphaBetaFive as Beta
open IsGroupHom

c = π'-comm 22 {A = S₊∙ 11}
module Source = Torsion A₅ c₅ 3
module Target = Torsion A₆ c₆ 3

private
  module M = Odd.Eleven
  module D = Cyclic 1 {C 3} idGroupEquiv fone refl
  module L = Chart 1 (C 2) idGroupEquiv
  E = suspMapπ'Hom {A = S₊∙ 10} 22
  include : GroupHom M.Odd.group Y
  include = fst , makeIsGroupHom (λ _ _ → refl)
  j = compGroupHom (GroupEquiv→GroupHom M.chart) include

  abstract
    raised : fst E Odd.Ten.generator ≡ M.generator
    raised = presinv (snd E) (fst (iterate 17 4 5) Beta.second)

    suspended : (i : fst (C 3)) → isInIm E (fst j i)
    suspended i = T.∣ pos (fst i) ℤ[ π'Gr 22 (S₊∙ 10) ]· Odd.Ten.generator ,
      homPresℤ· E Odd.Ten.generator (pos (fst i)) ∙ cong (pos (fst i) ℤ[ Y ]·_)
        (raised ∙ sym M.marked)
        ∙ sym (cong (fst j) (D.expand i) ∙ homPresℤ· j fone (pos (fst i))) ∣₁

abstract
  kernel : (x : fst A₅) → isInKer E₅ x → Period 2 A₅ x
  kernel x t = T.rec2 (ST.squash₂ _ _) (λ { (h , p) m →
    let module F = B.At.With h p m in
    T.rec (ST.squash₂ _ _) (λ { (i , e) → subst (Period 2 A₅) e
      (send {n = 2} F.V.rest i (L.period i)) }) (F.kernel x t) })
    SixJames.extension marked-eleven

module Over (h : SixJames.James) (p : SixJames.Agreement h) where
  private
    module W = SixHopfSection.Over.Degree h p 22
    g = compGroupHom W.section (Torsion.scale A₆ c₆ 2)
    s = compGroupHom (GroupEquiv→GroupHom M.chart) (At.restriction c c₆ g 3)

    abstract
      reads : (i : fst (C 3)) → fst (H h) (fst (fst s i)) ≡ fst j i
      reads i = homPresℤ· (H h) (fst W.section (fst j i)) (pos 2)
        ∙ cong (pos 2 ℤ[ Y ]·_) (W.doubles (fst j i) (suspended i))
        ∙ snd (two 1) Y (fst j i) (snd (fst (fst M.chart) i))

    module Split = TorsionSequence.Split c₅ c₆ c E₅ (H h)
      (On.annihilate h p) (On.exact h p) 3 2 (two 1) kernel M.chart s reads

  chart : GroupEquiv (C 3 ⊕ Source.group) Target.group
  chart = Split.chart

  exponent : ((x : fst A₅) → Period 24 A₅ x) → (x : fst A₆) → Period 48 A₆ x
  exponent = Split.exponent 8 2 six

private
  module James = SelectedJamesPairs.At.With 3 encode one u letter
  module Selected = James.Value equiv-set Over.chart

basis : GroupEquiv (C 3 ⊕ Source.group) Target.group
basis = Selected.value

abstract
  upper : ((x : fst A₅) → Period 24 A₅ x) → (x : fst A₆) → Period 48 A₆ x
  upper bound x = T.rec (ST.squash₂ _ _) (λ v → Over.exponent (fst v) (snd v) bound x)
    SixJames.extension
