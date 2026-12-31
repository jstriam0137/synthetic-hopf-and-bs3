{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenFirstMarked where

-- The specified Moore half in π₂₀(S³), with James projection and double.

module Left where
  -- A specified extension to the Moore space, obtained by adjunction
  -- from the specified right nullhomotopy of η₃ · 2.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (isoFunInjective)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (toSuspPointed; ΩSuspAdjointIso; north; south; merid)
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import SuspendedEtaChain using (η₃)
  open import CofiberBottomComparison using (up; point; natural)
  open import LowMoore using (module Space)
  import HigherStems.TodaCofiber as Toda
  import StemSeven.EtaPre as Pre
  import EtaDoubleNull
  import SuspendedTrackKernel

  module M = Space 2 2
  V = Ω (S₊∙ 3)
  c = toSuspPointed (S₊∙ 2) ∘∙ HopfMap
  d = M.degree

  abstract
    value : up c ≡ η₃
    value = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

    left : c ∘∙ d ≡ const∙ _ _
    left = isoFunInjective (ΩSuspAdjointIso {A = S₊∙ 3} {B = S₊∙ 3})
      (c ∘∙ d) (const∙ _ _) (natural d c ∙ cong₂ _∘∙_ value (SuspendedTrackKernel.Pinch.At.ordinary 2 2)
        ∙ EtaDoubleNull.source 0 ∙ sym point)

  module At (g : S₊∙ 18 →∙ S₊∙ 3) where
    module C = Toda.For c d g
    f : M.M →∙ V
    f = C.extension left
    abstract
      bottom : f ∘∙ M.bottom ≡ c
      bottom = C.extension-restrict left
      top : (q : C.Bracket.RightNull) → M.top ∘∙ C.coextension q ≡ suspMap 17 g
      top q = C.coextension-collapse q ∙ Pre.With.to-normal g

module Origin where
  -- An expression E⁴g = η₇ Eκ₇ supplies an origin in the space of
  -- nullhomotopies of 2 E⁴g. The chosen track for 2η₇ suffices because
  -- multiplication by 2 is zero on the ambiguity, π₂₃(S⁷).
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isSetΠ)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
  open import Cubical.Algebra.Group.Morphisms using (isInKer)
  open import StableStems.Range using (module Stem)
  open import SuspendedEtaChain using (η₃)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import HigherStems.ScalarComposition using (degree)
  import StemSeven.EtaPre as Pre
  import TodaSelection
  module Choice = TodaSelection.Order using (module Along)
  import SuspendedTrackKernel
  import EtaDoubleNull
  open ST using (∣_∣₂)

  d = degree 2 2
  D = degree 6 2
  η = Stem.suspend 1 η₃ 4
  u = π'∘∙Hom 21 η
  s = suspMapπ'Hom {A = S₊∙ 7} 20
  up = compGroupHom (compGroupHom (suspMapπ'Hom {A = S₊∙ 3} 17) (suspMapπ'Hom 18))
    (compGroupHom (suspMapπ'Hom 19) (suspMapπ'Hom 20))
  Zero = (x : fst (π'Gr 22 (S₊∙ 7))) → isInKer (π'∘∙Hom 22 D) x

  private
    E : {X Y : Pointed₀} → (X →∙ Y) → (Susp∙ (typ X) →∙ Susp∙ (typ Y))
    E f = suspFun∙ (fst f)

  module At (kill : Zero) (g : S₊∙ 18 →∙ S₊∙ 3) where
    private
      module A = Choice.Along d g using (F; Null; R)
      module P = SuspendedTrackKernel.Post.At 21 D kill using (transport-null)

      abstract
        left : A.F 4 ≡ D
        left = cong E (cong E (cong E (SuspendedTrackKernel.Pinch.At.ordinary 2 2)
          ∙ SuspendedTrackKernel.Pinch.At.ordinary 3 2) ∙ SuspendedTrackKernel.Pinch.At.ordinary 4 2)
          ∙ SuspendedTrackKernel.Pinch.At.ordinary 5 2

        right : ∣ A.R 4 ∣₂ ≡ fst up ∣ g ∣₂
        right = cong ∣_∣₂ (Pre.With.to-normal (A.R 3)
          ∙ cong (suspMap 20) (Pre.With.to-normal (A.R 2)
            ∙ cong (suspMap 19) (Pre.With.to-normal (A.R 1)
              ∙ cong (suspMap 18) (Pre.With.to-normal g))))

        null : (f : S₊∙ 22 →∙ S₊∙ 8) → D ∘∙ (η ∘∙ f) ≡ const∙ _ _
        null f = sym (∘∙-assoc D η f) ∙ cong (_∘∙ f) (EtaDoubleNull.target 4)
          ∙ ΣPathP (refl , sym (rUnit refl))

    abstract
      origin : (b : fst (π'Gr 20 (S₊∙ 7))) → fst up ∣ g ∣₂ ≡ fst u (fst s b) → ST.∥ A.Null 4 ∥₂
      origin = ST.elim (λ _ → isSetΠ λ _ → ST.squash₂) λ f e →
        ST.map (λ q → cong (_∘∙ A.R 4) left ∙ q)
          (P.transport-null (right ∙ e) (null (suspMap 20 f)))

module Torsion where
  -- The two relevant torsion tests for selecting the right track.
  -- Degree 2 kills π₂₃(S⁷). The kernel of E⁴ on π₁₉(S³) is odd,
  -- so its postcomposition with the adjoint of η₃ vanishes.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import BS3OctonionicProjection using (projection)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import SuspendedEtaChain using (η₃)
  open import SuspendedEtaChain using (four-three-square)
  open import SuspensionComposition using (iterate)
  open import CofiberBottomComparison using (up; natural; point; mono)
  open Left using (c; value)
  open Origin using (Zero)
  open import SixteenEntrance using (comparison; module Three)
  open import SixteenFromFive using (recover; exponent)
  open import SixteenFifthMono using (injective)
  open import SixteenSixExponent using (A₇)
  open import SixteenThirdBinary using (module Bit)
  import TodaSelection
  module Degree = TodaSelection.Degree
  import OctonionicSplitting as Oct
  import StemSeven.EtaPre as Pre
  open ST using (∣_∣₂)
  open IsGroupHom

  G = π'Gr 18 (S₊∙ 3)
  E⁴ = iterate 18 2 4
  post = π'∘∙Hom 18 c

  private
    e = Oct.splitting 22
    step = suspMapπ'Hom {A = S₊∙ 7} 22
    module O = GroupStr (snd (π'Gr 23 (S₊∙ 8)))
    module B = GroupStr (snd A₇)
    module H = GroupStr (snd (π'Gr 3 (S₊∙ 3)))
    M = π'Gr 19 (S₊∙ 3)
    φ = compGroupHom (suspMapπ'Hom {A = S₊∙ 3} 18) (π'∘∙Hom 19 η₃)

    abstract
      tail : (x : fst A₇) → fst (fst e) (1π' 24 , x) ≡ fst step x
      tail x = Oct.formula 22 (1π' 24) x ∙ cong (O._· fst step x)
        (pres1 (snd (π'∘∙Hom 23 projection))) ∙ O.·IdL _

      monic : isInjective step
      monic x t = cong snd (sym (retEq (fst e) (1π' 24 , x))
        ∙ cong (invEq (fst e)) (tail x ∙ t ∙ sym (pres1 (snd e)))
        ∙ retEq (fst e) (1π' 24 , B.1g))

      ternary : (x : fst G) → isInKer E⁴ x → Period 3 G x
      ternary x t = cong fst (sym (retEq (fst comparison) z)
        ∙ cong (invEq (fst comparison)) (recover injective (fst (fst comparison) z) (homPresℤ· E⁴ x (pos 3)
          ∙ cong (pos 3 ℤ[ A₇ ]·_) t ∙ rUnitℤ· A₇ (pos 3))
          ∙ sym (pres1 (snd comparison))) ∙ retEq (fst comparison) (GroupStr.1g (snd Bit.group)))
        where
        z : fst Bit.group
        z = pos 3 ℤ[ G ]· x , sym (multiply G x 2 3) ∙ Three.exponent x

      two : (x : fst G) → Period 2 M (fst φ x)
      two = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        send {n = 2} (Pre.With.At.by u (S₊∙ 3)) ∣ η₃ ∣₂
          (cong (∣ η₃ ∣₂ H.·_) (H.·IdR _) ∙ four-three-square ∣ η₃ ∣₂)

      zero : (x : fst G) → isInKer E⁴ x → isInKer φ x
      zero x t = sym (snd (inverse 2 3 1 1 refl) M (fst φ x) (two x))
        ∙ GroupStr.·IdR (snd M) _ ∙ send {n = 3} φ x (ternary x t)

  abstract
    above : Zero
    above = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      monic _ (sym (Degree.Action.post 22 6 2 u) ∙ send {n = 2} step ∣ u ∣₂ (exponent ∣ u ∣₂))

    below : (x : fst G) → isInKer E⁴ x → isInKer post x
    below = ST.elim (λ _ → isProp→isSet λ _ _ → funExt λ _ → ST.squash₂ _ _ _ _)
      λ u t → mono (c ∘∙ u) (const∙ _ _)
        (cong ∣_∣₂ (natural u c ∙ cong₂ _∘∙_ value (Pre.With.to-normal u))
          ∙ zero ∣ u ∣₂ t ∙ cong ∣_∣₂ (sym point))

-- The half y reads as E²x under H₃ and 2y = η₃η₄ E²x.
-- Its extension of η₃ is fixed. Its coextension of x is chosen
-- by ordering the attained tracks at S⁷ in the sixteenth chart.
-- The remaining differences lie in the odd summand of π₁₉(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_; ≃-×)
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Data.Fin using (Fin; fone; factorEquiv)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSetFin; EquivPresIsFinSet)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThreeByThree using (send; Period)
open import FifteenFifthInclusion using (x; a; E²)
open import SixteenLowCharts using (nineteen-three)
open import SixteenSelectedCharts using (twenty-three-seven)
open Origin using (up; module At)
open Left using (c; d; left)
open Torsion using (above; below)
open import SeventeenEtaKappa using (four)
open import KappaSeven using (κ₇)
open import JamesTest using (James; Agreement)
open import MooreJamesHalf using (module L; η²)
import FifteenThirdBinary as Previous
import ReflectingJamesReadout as James
import SuspendedTrackKernel as Track
import MooreJamesThird as Moore
import TodaSelection
module Degree = TodaSelection.Degree
import HigherStems.TodaNullVariation as Variation
open ST using (∣_∣₂)

G = π'Gr 19 (S₊∙ 3)
q = π'∘∙Hom 19 η²
private
  U = π'Gr 17 (S₊∙ 3)
  A = L.Source.up 18
  V = π'Gr 18 (S₊∙ 3)
  W = π'Gr 22 (S₊∙ 7)
  T₀ : fst G → fst G
  T₀ z = pos 2 ℤ[ G ]· z
  open Moore.Suspension 17 using (E; injective)

  abstract
    finite : isFinSet (fst V)
    finite = EquivPresIsFinSet (compEquiv (invEquiv (factorEquiv {4} {3}))
      (compEquiv (≃-× (invEquiv (factorEquiv {2} {2})) (idEquiv _))
        (fst nineteen-three))) (EquivPresIsFinSet (SumFin≃Fin 12) isFinSetFin)

    labels : fst W ≃ Fin 16
    labels = compEquiv (invEquiv (fst twenty-three-seven))
      (compEquiv (≃-× (idEquiv _) (compEquiv (≃-× (idEquiv _) (factorEquiv {2} {2}))
        (factorEquiv {2} {4}))) (factorEquiv {2} {8}))

    two : Period 2 U x
    two = snd (fst (fst Previous.chart) fone)

  Read : fst G → Type₀
  Read z = ((h : James) → Agreement h → fst (L.H h 18) z ≡ a) × (T₀ z ≡ fst q a)
  Marked = Σ (fst G) Read
  prop : (z : fst G) → isProp (Read z)
  prop z = isProp× (isPropΠ λ _ → isPropΠ λ _ → ST.squash₂ _ _) (ST.squash₂ _ _)
  set = isSetΣSndProp ST.squash₂ prop

  module For (g : S₊∙ 18 →∙ S₊∙ 3) (e : ∣ g ∣₂ ≡ x) where
    module J = Track.At d g using (module Select; Null; delta)
    module B = Left.At g using (module C; bottom; f; top)
    module D = Variation.For c d g using (right-variation)
    abstract
      exists : T.∥ J.Null 0 ∥₁
      exists = Iso.fun ST.PathIdTrunc₀Iso (injective _ (sym (Degree.Action.post 17 2 2 g)
        ∙ send {n = 2} E ∣ g ∣₂ (cong (pos 2 ℤ[ U ]·_) e ∙ two)))

    module Pick = J.Select 4 finite labels exists (At.origin above g κ₇ (cong (fst up) e ∙ four))
      using (attained; difference)

    module With (r : J.Null 0) where
      v = B.C.coextension r
      z = fst A ∣ B.f ∘∙ v ∣₂
      module Readout (h : James) (p : Agreement h) =
        Moore.On.Evaluate h p B.f (cong ∣_∣₂ B.bottom) 17 g v (B.top r)

      abstract
        proof : Read z
        proof = (λ h p → Readout.hopf h p ∙ cong (fst E²) e) ,
          T.rec (ST.squash₂ _ _) (λ p → Readout.twice James.james p ∙ cong (fst q) (cong (fst E²) e))
            James.comparison

    abstract
      choose : Marked
      choose = T.rec→Set set (λ i → With.z (fst i) , With.proof (fst i))
        (λ i j → Σ≡Prop prop (cong (fst A)
          (cong ∣_∣₂ (B.C.factorization left (fst i))
            ∙ D.right-variation left (fst i) (fst j) (below (J.delta 0 (fst i) (fst j)) (Pick.difference i j))
            ∙ cong ∣_∣₂ (sym (B.C.factorization left (fst j)))))) Pick.attained

  abstract
    obtain : (z : fst U) → z ≡ x → Marked
    obtain = ST.elim (λ _ → isSetΠ λ _ → set) For.choose

  result = obtain x refl

y : fst G
y = fst result

abstract
  hopf : (h : James) → Agreement h → fst (L.H h 18) y ≡ a
  hopf = fst (snd result)

  twice : pos 2 ℤ[ G ]· y ≡ fst q a
  twice = snd (snd result)
