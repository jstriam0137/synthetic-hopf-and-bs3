{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCommonBranches where

-- Compare two branch labels at the same corrected datum. The
-- triangle can point either way. Only its effect on the actual
-- homotopy class is required to be unique.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T

private module ProbeCommonAction where
  -- Match the fourth-stage corrections over a fixed map, retaining
  -- the path between the two actions on the whole base.

  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.AbGroup.Base
  open import AdamsTerms using (H; module At)
  import TwentyRelativeStage as Stage

  private module CorrectedRowMatch where
    -- Transport both corrected references by a common match of rows.
    -- The indicated change has a prescribed sixth track.
    open import Cubical.Data.Bool using (false)
    import Cubical.Data.Sum as Sum
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
    open import AdamsStage using (Spots; module State)
    open import StableProfiles using (P2; P3; R3)
    open import TwentyRelativeDomain using (Q)
    import TwentyFoldRead
    import TwentyRelativeMatch
    import TwentyRelativeTranslation
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    import BinaryJoinedLines as Join

    module Over (X : Pointed₀) (o : Spots P3 42 X)
      (ready : State.Ready P3 42 X o 32)
      (presented : State.From.Presented P3 42 X o P2 R3 32) where
      module A = Stage.At false X o ready presented using (Realization)
      module B = TwentyRelativeMatch.Over false X o using (Y; m; module Pair)
      private module Tgt = TwentyFoldRead.On false X o using (module C; read)
      open B using (Y; m)
      private
        module V₄ = AbGroupStr (snd (H Y 61))
        module V₅ = AbGroupStr (snd (H Y 63))
      turn = TwentyRelativeTranslation.Over.turn false X o ready presented
      module Rows (v w : A.Realization) where
        r s : Spots Q 41 Y
        r i = fst (v i)
        s i = fst (w i)
        b₄ = ∣ r (4 , tt) ∣₂
        c₄ = ∣ s (4 , tt) ∣₂
        b₅ = ∣ r (5 , tt) ∣₂
        c₅ = ∣ s (5 , tt) ∣₂
        first = SqRed⁺ 60 1 ∣ m ∣₂
        last = SqRed⁺ 60 3 ∣ m ∣₂
        Matches = B.Pair.Matches r s

        module Given (row0 : ∣ r (0 , tt) ∣₂ ≡ ∣ s (0 , tt) ∣₂)
          (row1 : ∣ r (1 , tt) ∣₂ ≡ ∣ s (1 , tt) ∣₂)
          (row2 : ∣ r (2 , tt) ∣₂ ≡ ∣ s (2 , tt) ∣₂)
          (same : ∣ s (3 , tt) ∣₂ ≡ ∣ r (3 , tt) ∣₂)
          (alternatives : T.∥ (c₅ ≡ b₅) ⊎ (c₅ ≡ b₅ V₅.+ last) ∥₁) where
          private
            module K = TwentyRelativeTranslation.Over false X o ready presented w using (Result; turn; realizes)
            module Complete (θ : Y →∙ Y)
              (q : ∣ s (5 , tt) ∘∙ θ ∣₂ ≡ c₅) where
              abstract
                fifth : T.∥ (∣ s (5 , tt) ∘∙ θ ∣₂ ≡ b₅) ⊎ (∣ s (5 , tt) ∘∙ θ ∣₂ ≡ b₅ V₅.+ last) ∥₁
                fifth = T.map (Sum.map (q ∙_) (q ∙_)) alternatives

            abstract
              fixed : b₄ V₄.+ c₄ ≡ 0ₕ∙ 61 → T.∥ Matches (idfun∙ Y) ∥₁
              fixed eq = T.map (λ e → record
                { projection = ∘∙-idˡ Tgt.C.projection
                ; fold = cong ∣_∣₂ (∘∙-idˡ Tgt.read)
                ; row0 = cong ∣_∣₂ (∘∙-idˡ (s (0 , tt))) ∙ sym row0
                ; row1 = cong ∣_∣₂ (∘∙-idˡ (s (1 , tt))) ∙ sym row1
                ; row2 = cong ∣_∣₂ (∘∙-idˡ (s (2 , tt))) ∙ sym row2
                ; row3 = cong ∣_∣₂ (∘∙-idˡ (s (3 , tt))) ∙ same
                ; row4 = cong ∣_∣₂ (∘∙-idˡ (s (4 , tt))) ∙ sym (Join.At.cancel (H Y 61) (At.red-two Y 61) b₄ c₄ eq)
                ; row5 = e })
                (Complete.fifth (idfun∙ Y) (cong ∣_∣₂ (∘∙-idˡ (s (5 , tt)))))

              move : b₄ V₄.+ c₄ ≡ first → (θ : Y →∙ Y) → K.Result θ → T.∥ Matches θ ∥₁
              move eq θ z = T.map (λ e → record
                { projection = S.projection
                ; fold = S.fold
                ; row0 = S.row0 ∙ sym row0
                ; row1 = S.row1 ∙ sym row1
                ; row2 = S.row2 ∙ sym row2
                ; row3 = S.row3 ∙ same
                ; row4 = S.row4 ∙ V₄.+Comm c₄ first ∙ cong (V₄._+ c₄) (sym eq)
                  ∙ sym (V₄.+Assoc b₄ c₄ c₄) ∙ cong (b₄ V₄.+_) (At.red-two Y 61 c₄) ∙ V₄.+IdR b₄
                ; row5 = e }) (Complete.fifth θ S.row5)
                where module S = K.Result z

          abstract
            stationary : b₄ V₄.+ c₄ ≡ 0ₕ∙ 61 → T.∥ Matches (idfun∙ Y) ∥₁
            stationary = fixed

            shifted : b₄ V₄.+ c₄ ≡ first → T.∥ Matches K.turn ∥₁
            shifted eq = move eq K.turn K.realizes

  open import Cubical.Data.Bool using (false; true)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺Hom)
  open import StableTower using (T₁₂; x₃)
  import StableTimeline
  import TwentyRelativeDomain
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
  open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

  import ProbeAgreement
  import TwentyRelativeVariation
  import BinaryAction
  import RelativeThirdCoordinate

  module Over (tower : T₁₂) where
    open StableTimeline.Over tower using (t₃; X₃; o₃)
    ready = fst (snd (snd (x₃ t₃)))
    presented = snd (snd (snd (x₃ t₃)))
    open Stage.At false X₃ o₃ ready presented using (Realization)
    Y = TwentyRelativeDomain.On.next false X₃ o₃
    module R = CorrectedRowMatch.Over X₃ o₃ ready presented using (turn)
    module X = RelativeThirdCoordinate.Over false X₃ o₃ using (m; t; reads)

    module For {U : Pointed₀} (χ : AbGroupHom (H U 63) Scalars) (g : U →∙ Y) where
      test : AbGroupHom (H Y 61) Scalars
      test = compGroupHom (SqRed⁺Hom 61 2) (compGroupHom (coHomHom∙ 63 g) χ)
      action : Realization → Y →∙ Y
      action v = BinaryAction.apply (R.turn v) (fst test ∣ fst (v (4 , tt)) ∣₂)
      private
        module L = AbGroupStr (snd (H Y 61))
        module J = AbGroupStr (snd (H Y 63))

      Aligned : Realization → Realization → Type
      Aligned r s = Σ[ θ ∈ (Y →∙ Y) ]
        CorrectedRowMatch.Over.Rows.Matches X₃ o₃ ready presented r s θ × (action s ≡ θ ∘∙ action r)

      module Pair (p q : Realization) where
        open CorrectedRowMatch.Over.Rows X₃ o₃ ready presented p q
          using (r; s; b₄; c₄; b₅; c₅; first; last)
        Output = Aligned p q ⊎ Aligned q p
        module Given (a : ProbeAgreement.Over.For.Agree tower p q) where
          private
            open ProbeAgreement.Over.For.With tower p q a using (same₀; same₁; same₂; same; fifth)
            module K = BinaryAction.At (R.turn q) (H Y 61) test b₄ c₄ first using (Either; Result; compare)
            abstract
              other : T.∥ (b₅ ≡ c₅) ⊎ (b₅ ≡ c₅ J.+ last) ∥₁
              other = T.map (λ where
                (inl z) → inl (sym z)
                (inr z) → inr (sym (cong (J._+ last) z ∙ sym (J.+Assoc b₅ last last)
                  ∙ cong (b₅ J.+_) (At.red-two Y 63 last) ∙ J.+IdR _))) fifth

              fourth : T.∥ K.Either ∥₁
              fourth = TwentyRelativeVariation.Over.AtPair.row4 false X₃ o₃ ready presented p q

            module F = CorrectedRowMatch.Over.Rows.Given X₃ o₃ ready presented p q
              same₀ same₁ same₂ same fifth using (stationary; shifted)
            module B = CorrectedRowMatch.Over.Rows.Given X₃ o₃ ready presented q p
              (sym same₀) (sym same₁) (sym same₂) (sym same) other using (shifted)
            abstract
              align : K.Result → T.∥ Output ∥₁
              align (inl (e , h)) = T.map (λ k → inl (idfun∙ Y , k , h)) (F.stationary e)
              align (inr (e , inl h)) = T.map (λ k → inl (R.turn q , k , h)) (F.shifted e)
              align (inr (e , inr h)) = T.map (λ k → inr (R.turn p , k , h))
                (B.shifted (L.+Comm c₄ b₄ ∙ e))
          abstract
            compare : fst χ (coHomFun∙ 63 g ∣ X.t ∣₂) ≡ true → T.∥ Output ∥₁
            compare live = T.rec T.squash₁ (λ e → align (K.compare signal e)) fourth
              where
              signal : fst test first ≡ true
              signal = cong (fst χ) (cong (coHomFun∙ 63 g) (sym X.reads)) ∙ live

private module TwentyRelativeMatched where
  -- A change of realization carries a chosen branch to a branch with
  -- the same orientation b. Only row four and the two projections matter.
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Data.Bool.Base using (false)
  open import Cubical.Data.Nat using (suc)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; coHomFun∙)
  open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
  open import ThreeCellLines using (module U)
  open import StableTower using (T₁₂)
  open import TwentyRelativeStage using (module M)
  import TwentyRelativeStart
  import TwentyRelativeMatch
  import TwentyRelativeBranches
  import TwentyRelativeCommon
  import StableTimeline
  open ST using (∣_∣₂)

  module Over (t : T₁₂) where
    open StableTimeline.Over t using (o₃; X₃)
    open TwentyRelativeStart.Over t using (Start; Realization; Fold; Good; Oriented; read; module C; module For)
    private module Common = TwentyRelativeCommon.Over t

    module Pair (v v′ : Realization) (θ : C.next →∙ C.next) where
      module A = TwentyRelativeBranches.Over.At t v
      module B = TwentyRelativeBranches.Over.At t v′
      module F = TwentyRelativeMatch.Over.Pair false X₃ o₃ (λ i → fst (v i)) (λ i → fst (v′ i)) θ

      Covers : A.Branch → B.Branch → Type₀
      Covers z w = (A.tag z ≡ B.tag w) × (B.step ∘∙ B.map w ≡ θ ∘∙ (A.step ∘∙ A.map z))

      module With (m : F.Matches) (s : T.∥ Start v′ ∥₁) where
        private
          open F.Matches m
          module At (b : Oriented) (u : Good b) (x : A.Map) (p : A.Display b x) where
            z : A.Branch
            z = b , u , x , p
            a = A.step ∘∙ x
            a′ = θ ∘∙ a
            module V = Coordinates {L = M.coordinates} (λ i → fst (v′ i)) a′

            abstract
              pr : For.Projection b a′
              pr = sym (∘∙-assoc C.projection θ a) ∙ cong (_∘∙ a) projection ∙ fst p

              track : Fold a′
              track = cong ∣_∣₂ (sym (∘∙-assoc read θ a)) ∙ cong (ST.map (_∘∙ a)) fold ∙ snd p

              four : ∣ fst (v′ (4 , tt)) ∘∙ a′ ∣₂ ≡ 0ₕ∙ 61
              four = cong ∣_∣₂ (sym (∘∙-assoc (fst (v′ (4 , tt))) θ a))
                ∙ cong (coHomFun∙ 61 a) row4
                ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61)
                  (funExt λ y → λ i → snd (fst x y) i (4 , tt)))

              edges : Common.Edges v′ a′
              edges = Common.At.ForRealization.clear b u a′ pr track v′ s

              coefficients : V.CoordinateZero
              coefficients (0 , _) = U.small 44 (13 , refl) _
              coefficients (1 , _) = U.small 51 (6 , refl) _
              coefficients (2 , _) = U.small 53 (4 , refl) _
              coefficients (3 , _) = fst edges
              coefficients (4 , _) = four
              coefficients (5 , _) = snd edges
              coefficients (suc (suc (suc (suc (suc (suc _))))) , ())

            result : V.LiftData → Σ[ w ∈ B.Branch ] Covers z w
            result (y , j) = (b , u , y , (cong (C.projection ∘∙_) j ∙ pr) , subst Fold (sym j) track) ,
              refl , j

            abstract
              obtain : T.∥ Σ[ w ∈ B.Branch ] Covers z w ∥₁
              obtain = T.map result (V.merely-lift coefficients)

        abstract
          carry : (z : A.Branch) → T.∥ Σ[ w ∈ B.Branch ] Covers z w ∥₁
          carry (b , u , x , p) = At.obtain b u x p

          both : T.∥ Start v ∥₁ → T.∥ Σ[ z ∈ A.Branch ] Σ[ w ∈ B.Branch ] Covers z w ∥₁
          both r = T.rec T.squash₁ (λ z → T.map (z ,_) (carry z)) (T.rec T.squash₁ A.begin r)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂; squash₂)
open import StableTower using (T₁₂)
open import KappaNuSquare using (X)
open import TwentyRelativeSelection using (Line)
open import ProbeContext using (module Reading)
import TwentyCalibratedRoot as Root
import TwentyRelativeSelection

import TwentyRelativeBranches
import TwentyRelativeCommon
import ProbeRowAgreement
import ProbeCommonTrial
import ProbeCommonBase

import ProbeCommonBit
private module G = GroupStr (snd X)

module Over (t : T₁₂) where
  open Root.Over t using (Test; Branch; read; tag; separate)
  open TwentyRelativeSelection.Over t using (Realization)
  open ProbeCommonBase.Over t using (Common)
  open ProbeCommonTrial.Over.At.Side t using (OK; f)
  open ProbeCommonTrial.Over.At.Side.For t using (Trial; label)
  module At (u : Common) where
    open ProbeCommonBase.Over.At t u using (g)
    module Action = ProbeCommonAction.Over.For t Reading.character g using (Aligned)
    Claim : Test → Line → Type
    Claim i y = OK u (fst i) × (Σ[ z ∈ Trial u (fst i) (snd (snd i)) ]
      label u (fst i) (snd (snd i)) z ≡ y)

    module Forward (i j : Test) (b : Branch i) (d : Branch j)
        (a : Claim i (read i b)) (a′ : Claim j (read j d))
        (w : Action.Aligned (fst i) (fst j)) where
      private
        module L = TwentyRelativeBranches.Over.At t (fst i) using (map; step)
        module R = TwentyRelativeBranches.Over.At t (fst j) using (map; step)
        module M = TwentyRelativeMatched.Over.Pair t (fst i) (fst j) (fst w) using (Covers)
        top = TwentyRelativeCommon.Over.At.top t (fst b) (fst (snd b)) (L.step ∘∙ L.map b)
          (fst (snd (snd (snd b)))) (snd (snd (snd (snd b))))
        module By (b′ : Branch j) (p : M.Covers b b′) where
          module V = ProbeCommonBit.Over.At.Pair.Given.On t u (fst i) (fst j)
            (f u (fst i)) (f u (fst j)) (fst w) (snd (snd w)) (fst (snd w))
            (snd (snd i)) (snd (snd j)) (fst (snd a)) (fst (snd a′))
            (L.map b) (R.map b′) (snd p) top using (agree)
          abstract
            same : tag i b ≡ tag j d
            same = fst p ∙ separate j b′ d (fst V.agree (sym (snd (snd a))) ∙ snd (snd a′))

      abstract
        same : tag i b ≡ tag j d
        same = T.rec (G.is-set _ _) (λ { (b′ , p) → By.same b′ p })
          (TwentyRelativeMatched.Over.Pair.With.carry t (fst i) (fst j)
            (fst w) (fst (snd w)) (fst (snd j)) b)

    abstract
      unique : (i j : Test) (b : Branch i) (d : Branch j) →
        Claim i (read i b) → Claim j (read j d) → tag i b ≡ tag j d
      unique i j b d a a′ = T.rec (G.is-set _ _) (λ where
        (inl w) → Forward.same i j b d a a′ w
        (inr w) → sym (Forward.same j i d b a′ a w))
        (ProbeCommonAction.Over.For.Pair.Given.compare t Reading.character g (fst i) (fst j)
          (ProbeRowAgreement.Over.For.Given.agree t (fst i) (fst j) (fst (snd i)) (fst (snd j)))
          (cong (fst Reading.character) (fst (snd (snd (fst a)))) ∙ Reading.marked))

  abstract
    coherent : (i j : Test) (b : Branch i) (d : Branch j) (u v : Common) →
      ∣ u ∣₂ ≡ ∣ v ∣₂ → At.Claim u i (read i b) → At.Claim v j (read j d) →
      tag i b ≡ tag j d
    coherent i j b d u v e a a′ =
      T.rec (G.is-set _ _) (λ h → At.unique u i j b d a
        (subst (λ z → At.Claim z j (read j d)) (sym h) a′)) (Iso.fun ST.PathIdTrunc₀Iso e)
