{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdAction where

private
  module ThirdIndivisible where
    -- When the suspended square is nonzero before entering J₂,
    -- its terminal-degree bracket remains indivisible by three
    -- after any correction coming from the bottom sphere.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    import Cubical.HITs.Sn.Multiplication
    import Cubical.HITs.Wedge
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.TorsionTransfer using (Inverse; module Torsion)
    import StemSeven.JamesReading as J
    import RimTen as R
    import TodaFibreDegree
    import ThirdPrimitive
    import ThirdCyclic
    open ThirdCyclic using (H)

    private
      open IsGroupHom
      abstract
        connected : isConnected 3 (typ J.stage)
        connected = connectedFunPresConnected 3 {f = fst J.read-word}
          (isConnectedSubtr 3 2 (isConnectedPath 5 (sphereConnected 5) _ _))
          (isConnectedFunSubtr 3 9 _ J.M.read-connected)

        low : isConnectedFun 3 (fst R.b)
        low = isConnectedFunSubtr 3 5 _ (inrConnected 8 (λ _ → tt)
          (Cubical.HITs.Wedge.fold⋁ ∘ J.J₂.W) (isConnected→isConnectedFun _
            (isConnectedRetractFromIso 8 (Cubical.HITs.Sn.Multiplication.IsoSphereJoin 3 3)
              (sphereConnected 7))))

    module B = TodaFibreDegree.On 9 {X = S₊∙ 4} (fst R.b) connected low
    open B using (K; F; enter; proj; δ)
    module O = ThirdPrimitive.Obstruction δ proj (π'-comm 8 {A = F}) B.projects

    private
      module A = GroupStr (snd H)
      module C = GroupStr (snd K)
      Z = π'Gr 8 (S₊∙ 3)

    module At (d : ℕ) (unit : Inverse 3 d)
      (z : fst Z) (period : pos 3 ℤ[ Z ]· z ≡ 1π' 9) (live : ¬ (z ≡ 1π' 9)) where
      private
        scale = Torsion.scale K (π'-comm 8 {A = F}) d
        abstract
          exclude : (v : fst K) → fst proj v ≡ fst R.E z →
            (x : fst K) → pos 3 ℤ[ K ]· x ≡ C.1g → ¬ (fst proj x ≡ fst proj (fst scale v))
          exclude v p x e q = live (sym (snd unit Z z period)
            ∙ cong (pos (fst unit) ℤ[ Z ]·_) (R.reflect x e (pos d ℤ[ Z ]· z)
              (q ∙ homPresℤ· proj v (pos d) ∙ cong (pos d ℤ[ π'Gr 9 (S₊∙ 4) ]·_) p
                ∙ sym (homPresℤ· R.E z (pos d))))
            ∙ Cubical.Algebra.Group.ZAction.rUnitℤ· Z (pos (fst unit)))

          scaled : (v : fst K) (u w : fst H) → pos 3 ℤ[ K ]· v ≡ fst δ u →
            isInIm enter w → pos 3 ℤ[ K ]· fst scale v ≡ fst δ (pos d ℤ[ H ]· (u A.· w))
          scaled v u w r inside = sym (homPresℤ· scale v (pos 3))
            ∙ cong (fst scale) (r ∙ sym (C.·IdR _) ∙ cong (fst δ u C.·_) (sym zero)
              ∙ sym (pres· (snd δ) u w)) ∙ sym (homPresℤ· δ (u A.· w) (pos d))
            where
            zero : fst δ w ≡ C.1g
            zero = T.rec (C.is-set _ _) (λ { (a , p) → cong (fst δ) (sym p) ∙ B.zero a }) inside

      module From (f : S₊∙ 7 →∙ S₊∙ 4) (g : S₊∙ 10 →∙ S₊∙ 7)
        (same : ∣ f ∘∙ g ∣₂ ≡ fst R.E z) where
        module M = B.Terminal f g 3

        abstract
          indivisible : (u : M.U.Candidate) (w : fst H) → isInIm enter w →
            (l : fst H) → ¬ (pos d ℤ[ H ]· (fst u A.· w) ≡ pos 3 ℤ[ H ]· l)
          indivisible u w inside l r = T.rec isProp⊥ (λ { (v , p , q) →
            O.indivisible _ (fst scale v) (scaled v (fst u) w q inside)
              (exclude v (p ∙ same)) l r }) (M.lift-value (fst u) (snd u))

private
  module ThirdValue where
    -- The two degree placements needed in the second James stage.
    -- For the middle placement choose a bracket already on S⁴.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
    open import SuspendedClasses using (normalize; compose-class)
    open import ThirdSquare using (Good)
    open import BetaOne as B using (α₁)
    open import RimInjection using (b)
    import RimTen
    import HigherStems.Toda as Toda
    import HigherStems.TodaNaturality as Natural

    module At (c : Good) where
      open Good c public using (a)
      z = ∣ a ∘∙ α₁ 1 ∣₂
      f = suspMap 5 a
      y = b ∘∙ f
      γ = α₁ 2
      module U = Toda.Bracket y γ (degree 9 3)
      module V = Toda.Bracket y (degree 6 3) γ
      module M = Toda.Bracket f (degree 6 3) γ
      module P = Natural.Post b f (degree 6 3) γ
      private
        E = suspMapπ'Hom {A = S₊∙ 3} 5

      abstract
        agreement : ∣ f ∘∙ γ ∣₂ ≡ fst RimTen.E z
        agreement = cong (fst (π'∘∙Hom 9 f)) (sym (B.step 1))
          ∙ cong ∣_∣₂ (cong₂ _∘∙_ (sym (normalize 5 a)) (sym (normalize 8 (α₁ 1))))
          ∙ sym (compose-class 1 a (α₁ 1))
          ∙ cong ∣_∣₂ (normalize 8 (a ∘∙ α₁ 1))

        left : ∣ y ∘∙ γ ∣₂ ≡ 1π' 10
        left = cong ∣_∣₂ (∘∙-assoc b f γ)
          ∙ cong (fst (π'∘∙Hom 9 b)) agreement ∙ Good.kernel c

        right : ∣ γ ∘∙ degree 9 3 ∣₂ ≡ 1π' 10
        right = source-degree 9 3 γ ∙ B.three 2

        exists : T.∥ U.Candidate ∥₁
        exists = U.from-null-classes left right

        initial : ∣ f ∘∙ degree 6 3 ∣₂ ≡ 1π' 7
        initial = source-degree 6 3 f ∙ sym (homPresℤ· E ∣ a ∣₂ (pos 3))
          ∙ cong (fst E) (Good.three c) ∙ IsGroupHom.pres1 (snd E)

        final : ∣ degree 6 3 ∘∙ γ ∣₂ ≡ 1π' 10
        final = cong (fst (π'∘∙Hom 9 (degree 6 3))) (sym (B.step 1))
          ∙ target-degree (α₁ 1) 3 ∙ cong (pos 3 ℤ[ π'Gr 9 (S₊∙ 7) ]·_) (B.step 1)
          ∙ B.three 2

        middle : T.∥ Σ[ v ∈ V.Candidate ] isInIm (π'∘∙Hom 10 b) (fst v) ∥₁
        middle = T.map (λ m → P.candidate m , T.∣ fst m , refl ∣₁)
          (M.from-null-classes initial final)

private
  module ThirdActionTest where
    -- A primitive class in the kernel of realization detects the action
    -- of the attaching map on the full three-part of the third stem.
    open import Cubical.Foundations.Prelude
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import StemSeven.JamesBoundary using (third-attaching)
    import StemSeven.JamesReading as J
    import StemSeven.EtaPre as Pre
    import StableStems.Third
    import HigherStems.HopfPrimary
    import BetaOne as B
    open import ThirdCyclic using (H; t; read; cyclic)
    import ThirdPrimitive
    open import ThirdCellTest using (a; b; twice; period)
    open import MixedJames using (A; attach)

    action = Pre.With.At.by (B.α₁ 5) J.stage
    private
      module M = GroupStr (snd A)
      open IsGroupHom

      abstract
        identify : fst action t ≡ b
        identify = cong (fst attach) (B.step 5 ∙ B.α₁-class 6)
          ∙ homPresℤ· attach ∣ StableStems.Third.generator 6 ∣₂ (pos 16)

        triple : pos 3 ℤ[ A ]· fst action t ≡ M.1g
        triple = sym (homPresℤ· attach ∣ suspMap 12 (B.α₁ 5) ∣₂ (pos 3))
          ∙ cong (fst attach) (cong (pos 3 ℤ[ HigherStems.HopfPrimary.Three.G 6 ]·_) (B.step 5)
              ∙ B.three 6) ∙ pres1 (snd attach)

      module Test = ThirdPrimitive.Action (π'-comm 9 {A = J.stage}) action t triple

    abstract
      detect : (w : fst H) → isInKer read w → ((l : fst H) → ¬ (w ≡ pos 3 ℤ[ H ]· l)) →
        isInKer action w → a ≡ 1π' 14
      detect w r i z = T.rec (ST.squash₂ _ _) (λ { (k , e) →
        sym (M.·IdR _) ∙ cong (a M.·_) (sym (twice ∙ sym identify ∙ Test.detect w i z k e))
          ∙ period }) (cyclic w r)

private
  module ThirdReflect where
    -- Four suspensions on π₁₂(S⁵) are injective integrally. Consequently
    -- every multiple can be tested after suspension into the stable range.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.HITs.Sn using (S₊∙)
    open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
    open import Cubical.Algebra.Group.Morphisms using (isInjective)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import BS3OctonionicProjection using (projection; spherical)
    open import UnstableClient using (double-injective)
    open import StemSeven.JamesDescent using (double)
    open import SuspensionComposition using (iterate)
    import StemSeven.Parity as P

    A = π'Gr 11 (S₊∙ 5)
    B = π'Gr 15 (S₊∙ 9)
    E = iterate 11 4 4

    abstract
      injective : isInjective E
      injective x e = double-injective x (P.On.mono projection spherical (fst double x) e)

      multiple : (n : ℕ) (x : fst A) →
        pos n ℤ[ B ]· fst E x ≡ 1π' 16 → pos n ℤ[ A ]· x ≡ 1π' 12
      multiple n x e = injective _ (homPresℤ· E x (pos n) ∙ e)

    reflect : (x : fst A) → pos 80 ℤ[ B ]· fst E x ≡ 1π' 16 → pos 80 ℤ[ A ]· x ≡ 1π' 12
    reflect = multiple 80

-- The two placements of three have complementary roles. Their
-- sum is killed by realization after multiplication by 80 and its
-- action on the three-primary Hopf class is zero. Its fibre boundary
-- still detects the unstable square, so the sum is primitive at three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import SevenFibreHopf using (module Adj)
open import SevenLowPeriods using (nine)
open import ThirdCyclic using (H; read)
open ThirdActionTest using (action; detect)
open import ThirdCellTest using (a)
open import MixedJames using (A)
import ThirdSquare
import ThirdShuffle
import ThirdRealization

private
  module M = GroupStr (snd H)
  module D = Adj (S₊∙ 4) 10
  module At (c : ThirdSquare.Good) where
    module V = ThirdValue.At c
    module P = ThirdRealization.At (ThirdSquare.Good.a c) (ThirdSquare.Good.raised c)
    module Q = ThirdShuffle.At V.y
    module R = ThirdIndivisible.At.From 80 (inverse 3 80 2 53 refl)
      V.z (nine V.z) (ThirdSquare.Good.nonzero c) V.f V.γ V.agreement
    S = π'Gr 10 (Ω (S₊∙ 5))

    module Pair (u : V.U.Candidate) (v : V.V.Candidate) where
      y = fst u M.· fst v
      w = pos 80 ℤ[ H ]· y

      abstract
        realization : isInKer read w
        realization = homPresℤ· read y (pos 80) ∙ isoFunInjective (fst D.adj) _ _
          (homPresℤ· D.up (fst read y) (pos 80)
            ∙ ThirdReflect.reflect (fst D.up (fst read y)) (P.post u v)
            ∙ sym (IsGroupHom.pres1 (snd D.up)))

        pre : isInKer action w
        pre = homPresℤ· action y (pos 80)
          ∙ cong (pos 80 ℤ[ A ]·_) (Q.pre u v) ∙ rUnitℤ· A (pos 80)

        finish : isInIm ThirdIndivisible.B.enter (fst v) → a ≡ 1π' 14
        finish h = detect w realization (R.indivisible u (fst v) h) pre

    abstract
      vanishing : a ≡ 1π' 14
      vanishing = T.rec2 (ST.squash₂ _ _) (λ u → λ { (v , h) → Pair.finish u v h })
        V.exists V.middle

abstract
  vanishing : a ≡ 1π' 14
  vanishing = T.rec (ST.squash₂ _ _) At.vanishing ThirdSquare.exists
