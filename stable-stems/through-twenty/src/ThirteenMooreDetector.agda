{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenMooreDetector where

-- A suspended bottom-cell class of M₁₃(3) detects every
-- indivisible stable image in stem 15. Suspend four times to
-- reach excision. In the last degree the preceding suspension
-- is only surjective, which suffices for the scalar formula.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import ThreeByThree using (send; Period)
open import SuspendedClasses using (pointed)
open import HigherStems.TodaNullVariation using (module SameLeftClass)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural

private module SuspendedMoorePeriod where
  -- The image of suspension on a degree-p Moore space has exponent
  -- p as soon as the first group above its bottom stem vanishes.
  -- The Puppe sequence is used with the *full* target ΩΣM, so no
  -- stable-range assumption is needed on the source of a class.
  open IsGroupHom
  open S using (∣_∣₂)
  open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
  open import Cubical.HITs.Susp using (Susp∙; toSuspPointed)
  open import Cubical.Homotopy.Group.SuspensionMap using (bot□; botᵣIso)
  open import Cubical.Algebra.Group.Exact using (ker∈im)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  import Puppe

  module At (n p : ℕ) where
    d = degree n p
    module A = PointedArrow d
    M = A.Cofiber
    B = Susp∙ (typ M)
    E = suspMapπ'Hom {A = M}
    module L = Puppe.Loops B using (module Sequence; H; pull)
    module Q = L.Sequence d using (at-cone; collapse; restrict)
    module R = Puppe.Spheres M using (sphere)
    private
      u : fst (L.H M)
      u = ∣ toSuspPointed M ∣₂
      abstract
        formula : (k : ℕ) (g : S₊∙ (suc k) →∙ M) →
          fst (fst (R.sphere k)) (fst (E k) ∣ g ∣₂) ≡ fst (L.pull g) u
        formula k g = cong (fst (fst (R.sphere k))) (cong ∣_∣₂ (bot□ {A = M} k g))
          ∙ cong ∣_∣₂ (Iso.ret (botᵣIso {A = M} (suc k)) (toSuspPointed M ∘∙ g))

        bottom : isInKer Q.restrict (pos p ℤ[ L.H M ]· u)
        bottom = homPresℤ· Q.restrict u (pos p) ∙ cong (pos p ℤ[ L.H (S₊∙ (suc n)) ]·_)
          (sym (formula n A.quotient))
          ∙ send {n = p} (GroupEquiv→GroupHom (R.sphere n)) _
            (send {n = p} (E n) ∣ A.quotient ∣₂
              (sym (source-degree n p A.quotient) ∙ cong ∣_∣₂ A.quotient-null))

    module Given (high : isContr (fst (π'Gr (suc (suc n)) B))) where
      private
        abstract
          trivial : (v : fst (L.H (S₊∙ (suc (suc n))))) → v ≡ ∣ const∙ _ _ ∣₂
          trivial v = sym (secEq e v) ∙ cong (fst e) (isContr→isProp high (invEq e v) (1π' _)) ∙ pres1 (snd (R.sphere (suc n)))
            where
            e : fst (π'Gr (suc (suc n)) B) Cubical.Foundations.Equiv.≃ fst (L.H (S₊∙ (suc (suc n))))
            e = fst (R.sphere (suc n))

          vanishes : Period p (L.H M) u
          vanishes = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
            ∙ cong (fst Q.collapse) (trivial v) ∙ pres1 (snd Q.collapse) })
            (ker∈im (Q.at-cone _) bottom)

      abstract
        period : (k : ℕ) (x : fst (π'Gr k M)) → Period p (π'Gr (suc k) B) (fst (E k) x)
        period k = S.elim (λ _ → S.isSetPathImplicit) λ g →
          let e = R.sphere k
              z = pos p ℤ[ π'Gr (suc k) B ]· fst (E k) ∣ g ∣₂
          in sym (retEq (fst e) z) ∙ cong (invEq (fst e))
            (homPresℤ· (GroupEquiv→GroupHom e) _ (pos p)
              ∙ cong (pos p ℤ[ L.H (S₊∙ (suc k)) ]·_) (formula k g)
              ∙ send {n = p} (L.pull g) u vanishes ∙ sym (pres1 (snd e)))
            ∙ retEq (fst e) _

open IsGroupHom
open S using (∣_∣₂)
open import Cubical.Foundations.Equiv using (secEq; invEq)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.Homotopy.Group.SuspensionMap using (isConnectedSuspMap)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import SuspendedClasses using (up∙; compose-class)
open import MooreThirteen using (d; M; inc; connected)
open import TernarySplice using (Z)
open import TernarySpliceObstruction using (Y; i)
import FibreConeExcision as Ex
import SuspendedCofiber

import LiteralRise
import Cubical.Data.Empty

private module P = SuspendedMoorePeriod.At 12 3 using (module Given; B; E)
W = π'Gr 28 P.B
test = P.E 27
read = compGroupHom i test
H = π'Gr 31 (S₊∙ 17)
module Sphere = LiteralRise.From 27 (S₊∙ 13) using (compare; rise)
stable = Sphere.rise 4
module Moore = LiteralRise.From 27 M using (compare; rise)
module Left = LiteralRise.From 28 P.B using (rise)
Indivisible : fst H → Type₀
Indivisible x = (z : fst H) → ¬ (pos 3 ℤ[ H ]· z ≡ x)

private
  e = degree 16 3
  post = π'∘∙Hom 31 e
  conn : isConnectedFun 17 (fst e)
  conn = isConnectedFunCancel' (fst e) (λ _ → tt) 17
    (isConnected→isConnectedFun _ (sphereConnected 17))
    (isConnected→isConnectedFun _ (isConnectedSubtr 17 1 (sphereConnected 17)))
  module E = Ex.Attachment 31 17 16 refl (sphereConnected 17) e conn using (Y; j; kernel)
  module A = PointedArrow e using (quotient-null)
  module X = SuspendedCofiber.On.At d 4 E.Y using (Extension; extend)
  high = π'∘∙Hom 31 E.j
  F = SuspendedClasses.S 4 M

  abstract
    scalar : (v : fst H) → fst post v ≡ pos 3 ℤ[ H ]· v
    scalar = S.elim (λ _ → S.isSetPathImplicit) λ g →
      T.rec (S.squash₂ _ _) (λ { (v , t) → cong (fst post) (cong ∣_∣₂ (sym t))
        ∙ target-degree v 3 ∙ cong (pos 3 ℤ[ H ]·_) (cong ∣_∣₂ t) })
        (isConnectedSuc→isSurjection (isConnectedSuspMap 30 15) g)

    raised : ∣ up∙ 4 d ∣₂ ≡ ∣ e ∣₂
    raised = cong (S.map (λ f → suspFun∙ (fst f)))
      (cong (S.map (λ f → suspFun∙ (fst f)))
        (cong (S.map (λ f → suspFun∙ (fst f))) (ordinary-degree-class 12 3)
          ∙ ordinary-degree-class 13 3) ∙ ordinary-degree-class 14 3) ∙ ordinary-degree-class 15 3

    extend : X.Extension E.j
    extend = X.extend E.j (cong (fst (π'∘∙Hom 16 E.j)) raised ∙ cong ∣_∣₂ A.quotient-null)

    natural : (v : F →∙ E.Y) → ∣ v ∘∙ up∙ 4 inc ∣₂ ≡ ∣ E.j ∣₂ →
      (x : fst Z) → fst (π'∘∙Hom 31 v) (fst (Moore.rise 4) (fst i x)) ≡ fst high (fst stable x)
    natural v p = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong (fst (π'∘∙Hom 31 v)) (sym (Moore.compare 4 (inc ∘∙ f)) ∙ compose-class 4 inc f)
      ∙ cong ∣_∣₂ (sym (∘∙-assoc v (up∙ 4 inc) (up∙ 4 f)))
      ∙ cong (S.map (_∘∙ up∙ 4 f)) p ∙ cong (fst high) (Sphere.compare 4 f)

abstract
  period : ((w : fst (π'Gr 13 M)) → w ≡ 1π' 14) → (x : fst Y) → Period 3 W (fst test x)
  period vanish = P.Given.period (isOfHLevelRespectEquiv 0
    (fst (SuspendedClasses.step M 12 13 connected (10 , refl))) (1π' 14 , λ x → sym (vanish x))) 27

  detects : (x : fst Z) → Indivisible (fst stable x) → ¬ isInKer read x
  detects x p t = T.rec Cubical.Data.Empty.isProp⊥ (λ { (v , r) → T.rec Cubical.Data.Empty.isProp⊥
    (λ { (w , k) → p w (sym (scalar w) ∙ k) }) (E.kernel _ (sym (natural v r x)
      ∙ cong (fst (π'∘∙Hom 31 v)) (cong (fst (Left.rise 3)) t ∙ pres1 (snd (Left.rise 3)))
      ∙ pres1 (snd (π'∘∙Hom 31 v)))) }) extend
