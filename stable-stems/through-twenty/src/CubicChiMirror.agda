{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicChiMirror where

-- Put the two Toda classes at the same sphere dimension. The sign
-- of three suspensions cancels the sign of the mirror comparison.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module CubicMirror where
  -- The required signed reversal of the degree-three brackets at
  -- sphere dimension nineteen.

  private module CubicMirrorAxes where
    -- Put the letters on S⁶, S², S⁹, respectively. Their triple join
    -- lands on S¹⁹. Only the σ over S⁹ in the other variable has an
    -- odd orientation sign.
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.HITs.Join using (join→)
    open import Cubical.HITs.Susp using (north)
    open import SuspensionComposition using (S; module Along)
    open import SphereJoinRow using (module Vertical; module Cubic; horizontal; up)
    open import TodaMirror using (Mirror)
    open import ThreeFactorMirror using (module Adjacent)
    open Adjacent using (Null; split-left; split-right; joined)

    module At (a : S 8 →∙ S 5) (d : S 1 →∙ S 1) (s : S 15 →∙ S 8) where
      module D = Vertical 1 1 8 d refl refl (Along.ordinary 1 1 8 d) refl
      module E = Vertical 1 1 5 d refl refl (Along.ordinary 1 1 5 d) refl
      module G = Vertical 15 8 1 s refl refl (Along.ordinary 15 8 1 s) refl
      module J = Cubic s

      a₀ = up 8 5 1 a
      d₀ = up 1 1 15 d

      F = up 11 8 8 a₀
      K = up 11 8 15 a₀
      d₁ = up 11 11 8 D.positive
      d₂ = up 8 8 15 E.positive
      G₁ = J.C.positive
      G₂ = J.B.opposite

      private
        abstract
          left : (a₀ ∘∙ D.positive ≡ const∙ _ _) → Null (join→ (fst a) (fst d))
          left t = subst Null (sym (split-left (fst a) (fst d))) (transport
            (λ i → Null (horizontal 8 5 1 a (~ i) ∘ D.even 18 refl (~ i))) (north , λ x i → fst (t i) x))

          right : (G.positive ∘∙ d₀ ≡ const∙ _ _) → Null (join→ (fst d) (fst s))
          right t = subst Null (sym (split-right (fst d) (fst s))) (transport
            (λ i → Null (G.even 25 refl (~ i) ∘ horizontal 1 1 15 d (~ i))) (north , λ x i → fst (t i) x))

          inner : Null (join→ (fst a) (fst d)) → Null (join→ (fst d) (fst s)) →
            Mirror (join→ (fst a₀) (idfun _)) (join→ (fst D.positive) (idfun _))
              (join→ (idfun _) (fst s)) (join→ (idfun _) (fst s))
              (join→ (fst E.positive) (idfun _)) (join→ (fst a₀) (idfun _))
          inner l r = transport (λ i → Mirror
            (join→ (horizontal 8 5 1 a i) (idfun _)) (join→ (D.even 18 refl i) (idfun _))
            (join→ (idfun _) (fst s)) (join→ (idfun _) (fst s))
            (join→ (E.even 12 refl i) (idfun _)) (join→ (horizontal 8 5 1 a i) (idfun _)))
            (joined (fst a) (fst d) (fst s) north l r)

      abstract
        diagram : (p : a₀ ∘∙ D.positive ≡ const∙ _ _) (t : G.positive ∘∙ d₀ ≡ const∙ _ _) →
          Mirror (fst F) (fst d₁) (fst G₁) (fst G₂) (fst d₂) (fst K)
        diagram p q = transport (λ i → Mirror
            (horizontal 11 8 8 a₀ i) (horizontal 11 11 8 D.positive i) (J.C.even 150 refl i)
            (J.B.odd 112 refl i) (horizontal 8 8 15 E.positive i) (horizontal 11 8 15 a₀ i))
          (inner (left p) (right q))

  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn using (sphereConnected)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StableStems.Range using (module Stem)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import SuspensionComposition using (S; iterate; module Along)
  open import ThreeByThree using (send; Period)
  open import CubicRowGeometry
  open import BetaOne as B using (α₁)

  import TodaMirror
  open ST using (∣_∣₂)
  open IsGroupHom

  d' = degree 25 3
  private
    u = degree 1 3
    a = α₁ 1
    A = Stem.stabilize 7 7

  module At (s : Scalar) (x : Period 3 (Stem.G 7 7) ∣ For.U s ∣₂) where
    open For s
    module Ax = CubicMirrorAxes.At a u s
    module Target = TodaMirror.On
      (isConnectedSubtr 3 17 (sphereConnected 19))
      (isConnectedSubtr 3 20 (sphereConnected 22))
      (isConnectedSubtr 3 24 (sphereConnected 26))
      g e W V d' q

    private
      abstract
        base : Period 3 (Stem.G 7 0) ∣ s ∣₂
        base = sym (retEq (fst A) _) ∙ cong (invEq (fst A))
          (homPresℤ· (GroupEquiv→GroupHom A) ∣ s ∣₂ (pos 3)
            ∙ cong (pos 3 ℤ[ Stem.G 7 7 ]·_) (Along.computes 15 8 7 s) ∙ x ∙ sym (pres1 (snd A)))
          ∙ retEq (fst A) _

        left : ∣ Ax.a₀ ∘∙ Ax.D.positive ∣₂ ≡ 1π' 12
        left = cong (fst (π'∘∙Hom 11 Ax.a₀)) (raised 1 10) ∙ source-degree 11 3 Ax.a₀
          ∙ cong (pos 3 ℤ[ Stem.G 3 4 ]·_) (sym (Along.computes 8 5 3 a))
          ∙ send {n = 3} (iterate 8 5 3) ∣ a ∣₂ (B.three 1)

        right : ∣ Ax.G.positive ∘∙ Ax.d₀ ∣₂ ≡ 1π' 19
        right = cong (fst (π'∘∙Hom 18 Ax.G.positive)) (raised 1 17) ∙ source-degree 18 3 Ax.G.positive
          ∙ cong (pos 3 ℤ[ Stem.G 7 3 ]·_) (sym (Along.computes 15 8 3 s))
          ∙ send {n = 3} (iterate 15 8 3) ∣ s ∣₂ base

        F : ∣ Ax.F ∣₂ ≡ ∣ g ∣₂
        F = sym (Along.computes 8 5 13 a) ∙ sym (cong (fst (iterate 8 5 13)) (alpha 1)) ∙ alpha 14

        K : ∣ Ax.K ∣₂ ≡ ∣ q ∣₂
        K = sym (Along.computes 8 5 20 a) ∙ sym (cong (fst (iterate 8 5 20)) (alpha 1)) ∙ alpha 21

        adjust : fst Ax.F ≡ fst g → fst Ax.d₁ ≡ fst e → fst Ax.d₂ ≡ fst d' → fst Ax.K ≡ fst q →
          Ax.a₀ ∘∙ Ax.D.positive ≡ const∙ _ _ → Ax.G.positive ∘∙ Ax.d₀ ≡ const∙ _ _ → Target.Info
        adjust t l r u p q = transport (λ i → TodaMirror.Mirror (t i) (l i)
          (fst W) (fst V) (r i) (u i)) (Ax.diagram p q)

    abstract
      compare : T.∥ Target.Result ∥₁
      compare = T.rec3 T.squash₁ (λ t l r → T.rec3 T.squash₁ (λ u p q →
        Target.compare (adjust t l r u p q)) (free K)
        (Iso.fun ST.PathIdTrunc₀Iso left) (Iso.fun ST.PathIdTrunc₀Iso right))
        (free F) (free (raised 1 20)) (free (raised 1 24))

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Susp using (suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspensionComposition using (S; iterate; module Along)
open import VanishingClient using (fourth)
open import ThreeByThree using (send)
open import ThirdStageRaise using (step)
open import CubicRowGeometry using (h; k; q)
open import CubicRow using (Diagram)
open CubicMirror using (d')
open import CubicChi using (H)
open import BetaOne as B using (α₁)
import EighthClassification as Eight
import TodaCoset
import TodaPairRaise
import TodaSuspension
open ST using (∣_∣₂)
open IsGroupHom

E = iterate 26 15 3

private
  module A (a : S 25 →∙ S 18) where
    private
      module P = TodaCoset.For a d' q
      F = ℤGroup/ 2
      bit : (x : fst F) → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)
      bit = ℤ/2-elim {A = λ x → pos 2 ℤ[ F ]· x ≡ GroupStr.1g (snd F)} refl refl

      abstract
        two : (x : fst P.L) → pos 2 ℤ[ P.L ]· x ≡ 1π' 27
        two x = let e = Eight.eighth-stem 9 ; u = invEq (fst e) x in
          cong (pos 2 ℤ[ P.L ]·_) (sym (secEq (fst e) x))
          ∙ send {n = 2} (GroupEquiv→GroupHom e) u (≡-× (bit (fst u)) (bit (snd u)))

        l : (x : fst P.L) → fst P.pre x ≡ 1π' 30
        l = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          let x = fst P.pre ∣ u ∣₂ in
          sym (·IdR x) ∙ cong (x ·_) (sym (send {n = 2} P.pre ∣ u ∣₂ (two ∣ u ∣₂)))
            ∙ send {n = 3} (π'∘∙Hom 29 u) ∣ suspMap 28 q ∣₂
              (send {n = 3} (suspMapπ'Hom 28) ∣ q ∣₂ (B.three 21))
          where open GroupStr (snd H)

        r : (x : fst P.R) → fst P.post x ≡ 1π' 30
        r x = cong (fst P.post) (isContr→isProp (fourth 20) x _) ∙ pres1 (snd P.post)
    open P.Read idGroupHom l r public using (independent)

module At (w : Diagram) where
  open Diagram w hiding (module A)
  open CubicChi.At w
  private
    module Mirror = CubicMirror.At s first
    module T₀ = Mirror.Target
    module H₀ = GroupStr (snd H)
    u = Along.ordinary 22 15 1 L
    v = Along.ordinary 22 15 2 L
    module Twice = TodaPairRaise.Twice L h k u (degree 23 3) (α₁ 19) v (degree 24 3) (α₁ 20)
    module Once = TodaSuspension.Between v (degree 24 3) (α₁ 20)

    abstract
      arrow : ∣ suspFun∙ (fst v) ∣₂ ≡ ∣ V ∣₂
      arrow = cong (ST.map λ x → suspFun∙ (fst x))
        (sym (Along.computes 22 15 2 L)
          ∙ presinv (snd (iterate 22 15 2)) ∣ U ∣₂
          ∙ cong (GroupStr.inv (snd (Stem.G 7 9))) (Along.computes 22 15 2 U))

      raised : T₀.R.Member (H₀.inv (fst E (fst C.new₁)))
      raised = Once.member-at V d' q arrow (ordinary-degree-class 24 3) (step 20) _
        (Twice.send refl (ordinary-degree-class 22 3) (step 18) refl (ordinary-degree-class 23 3)
          (step 19) (fst C.new₁) (snd C.new₁))

      compare : T₀.Result → fst C.old₂ ≡ fst E (fst C.new₁)
      compare r = Right.independent W C.old₂ Z.p ∙ Z.law
        ∙ cong H₀.inv (A.independent V Z.q (_ , raised))
        ∙ GroupTheory.invInv H (fst E (fst C.new₁))
        where module Z = T₀.Result r

  abstract
    mirror : fst C.old₂ ≡ fst E (fst C.new₁)
    mirror = T.rec (ST.squash₂ _ _) compare Mirror.compare
