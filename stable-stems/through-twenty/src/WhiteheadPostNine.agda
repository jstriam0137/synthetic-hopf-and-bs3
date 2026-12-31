{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiteheadPostNine where

-- The two product axes factor through η by graded commutativity.
-- The remaining axis is a member of the marked μ-bracket.

private module CubeAnnihilator where
  open import Cubical.Foundations.Prelude hiding (Cube)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; isInKer)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
  open import SplitKernel using (C₂; Cube; a₁; a₂; a₃)

  private
    module P = GroupStr (snd Cube)
    o = GroupStr.1g (snd C₂)
    open IsGroupHom

  abstract
    vanishes : {A B : Group₀} (f : GroupHom A B) (e : GroupEquiv Cube A) →
      isInKer f (fst (fst e) a₁) → isInKer f (fst (fst e) a₂) → isInKer f (fst (fst e) a₃) →
      (z : fst A) → isInKer f z
    vanishes {A} {B} f e p q r z = cong (fst f) (sym (secEq (fst e) z)) ∙ all (invEq (fst e) z)
      where
      module B = GroupStr (snd B)
      x : fst Cube → fst A
      x = fst (fst e)
      F : fst Cube → Type₀
      F v = isInKer f (x v)
      zero : F P.1g
      zero = cong (fst f) (pres1 (snd e)) ∙ pres1 (snd f)
      add : (a b : fst Cube) → F a → F b → F (a P.· b)
      add a b s t = cong (fst f) (pres· (snd e) a b) ∙ pres· (snd f) (x a) (x b)
        ∙ cong₂ B._·_ s t ∙ B.·IdR _
      all : (v : fst Cube) → F v
      all (a , b , c) = subst F
        (≡-× (GroupStr.·IdR (snd C₂) a) (≡-×
          (GroupStr.·IdL (snd C₂) _ ∙ GroupStr.·IdR (snd C₂) b)
          (GroupStr.·IdL (snd C₂) _ ∙ GroupStr.·IdL (snd C₂) c)))
        (add (a , o , o) ((o , b , o) P.· (o , o , c))
          (ℤ/2-elim {A = λ k → F (k , o , o)} zero p a)
          (add (o , b , o) (o , o , c)
            (ℤ/2-elim {A = λ k → F (o , k , o)} zero q b)
            (ℤ/2-elim {A = λ k → F (o , o , k)} zero r c)))

private module WhiteheadPostMu where
  -- The shuffle reduces fμ to a product of an arbitrary 13-class by 8σ₂.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  import MuPeriod as Mu
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import HigherStems.ScalarComposition using (pinchMultiple-class)
  open import HigherStems.Ninth using (Candidate; left; middle; right; right-base)
  import HigherStems.HopfPrimary as Hopf
  import HigherStems.EtaPrimary as Eta
  import HigherStems.TodaCofiber as Cof
  import StemSeven.EtaPre as Pre
  import NineSpectrumShuffle as Shuffle

  private
    Z = π'Gr 19 (S₊∙ 6)
    X = π'Gr 12 (S₊∙ 6)
    module Zero = GroupTheory Z
    module M = GroupStr (snd Z)
    σ = Hopf.σ 2
    σ₁ = suspMap 17 σ
    σ₂ = suspMap 18 σ₁
    E = suspMapπ'Hom {A = S₊∙ 11} 17
    E' = suspMapπ'Hom {A = S₊∙ 12} 18
    pre = Pre.With.At.by σ₁ (S₊∙ 6)
    Y = π'Gr 17 (S₊∙ 11)
    W = π'Gr 19 (S₊∙ 13)

    abstract
      base : ∣ right-base ∣₂ ≡ pos 1800 ℤ[ Y ]· ∣ σ ∣₂
      base = sym (pinchMultiple-class 17 8 (Hopf.σ₂ 2))
        ∙ cong (pos 8 ℤ[ Y ]·_) (Hopf.σ₂-class 2)
        ∙ sym (multiply Y ∣ σ ∣₂ 8 225)

      suspended : ∣ suspMap 18 right ∣₂ ≡ pos 1800 ℤ[ W ]· ∣ σ₂ ∣₂
      suspended = cong (fst E') (cong (fst E) base
        ∙ homPresℤ· E ∣ σ ∣₂ (pos 1800)) ∙ homPresℤ· E' ∣ σ₁ ∣₂ (pos 1800)

  module At (f : S₊∙ 11 →∙ S₊∙ 6)
    (first : ∣ f ∘∙ left ∣₂ ≡ 1π' 12)
    (period : (x : fst X) → pos 60 ℤ[ X ]· x ≡ 1π' 13) where

    private
      module J = Shuffle.At f left middle right
      module Triple = J.R
      abstract
        first-null : PT.∥ J.L.Left ∥₁
        first-null = Iso.fun ST.PathIdTrunc₀Iso first

        even : (x : fst X) → pos 1800 ℤ[ X ]· x ≡ 1π' 13
        even x = multiply X x 30 60 ∙ cong (pos 30 ℤ[ X ]·_) (period x)
          ∙ rUnitℤ· X (pos 30)

    abstract
      outer : (x : fst X) → ST.map (_∘∙ suspMap 18 right) x ≡ M.1g
      outer = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong (fst (π'∘∙Hom 19 u)) suspended ∙ homPresℤ· (π'∘∙Hom 19 u) ∣ σ₂ ∣₂ (pos 1800)
          ∙ sym (homPresℤ· pre ∣ u ∣₂ (pos 1800)) ∙ cong (fst pre) (even ∣ u ∣₂)
          ∙ IsGroupHom.pres1 (snd pre)

      zero : (p : Triple.Left) (q : Triple.Right) → ST.map (f ∘∙_) (Triple.value p q) ≡ 1π' 20
      zero p q = PT.rec (ST.squash₂ _ _) (λ r → sym (Zero.invInv _)
        ∙ cong M.inv (sym (J.With.shuffle r p q (isConnectedSubtr 3 4 (sphereConnected 6)))
          ∙ outer (J.L.value r p)) ∙ Zero.inv1g) first-null

      vanishes : (c : Candidate) → ST.map (f ∘∙_) (fst c) ≡ 1π' 20
      vanishes c = PT.rec (ST.squash₂ _ _) (λ { (p , q , e) →
        cong (ST.map (f ∘∙_)) (sym e) ∙ zero p q }) (Mu.member c)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import StableStems.Range using (module Stem)
open import SixthSuspensionKernel using (module W)
open import SixthKernelEpsilon using (kills-eta)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (thirteen-six)
open import MuClassification using (Candidate; exists)
open import SplitKernel using (a₃)
import NineClassification
open NineClassification.Basis using (stable; first; second)
open import NineProducts using (by-η)
import NineSpectrumEta as Eta
import EighthClassification as Eight
module Cube = CubeAnnihilator

import MooreToda
open S using (∣_∣₂)

attach = π'∘∙Hom 19 W.w

private
  module Post = WhiteheadPostMu.At W.w kills-eta
    (Chart.period 59 (π'Gr 12 (S₊∙ 6)) thirteen-six)

  abstract
    factors : (v : π' 20 (S₊∙ 12)) → fst attach (S.map (Eta.E.marked 8 ∘∙_) v) ≡ 1π' 20
    factors = S.elim (λ _ → S.isSetPathImplicit) λ u →
      cong ∣_∣₂ (sym (∘∙-assoc W.w (Eta.E.marked 8) u))
        ∙ cong (S.map (_∘∙ u)) kills-eta ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

    products : (x : fst (Stem.G 8 0)) → fst attach (fst by-η x) ≡ 1π' 20
    products x = cong (fst attach) (sym (Eta.commute x))
      ∙ factors (fst (fst (Stem.stabilize 8 2)) x)

    third : (c : Candidate) → fst attach (fst (fst (stable c)) a₃) ≡ 1π' 20
    third c = Post.vanishes (fst (fst (stable c)) a₃ ,
      transport (sym (MooreToda.Chart.coordinates c a₃)) refl)

abstract
  vanishes : (x : π' 20 (S₊∙ 11)) → fst attach x ≡ 1π' 20
  vanishes x = T.rec (S.squash₂ _ _) (λ c → Cube.vanishes attach (stable c)
    (cong (fst attach) (first c) ∙ products Eight.ν̄)
    (cong (fst attach) (second c) ∙ products Eight.ση)
    (third c) x) exists
