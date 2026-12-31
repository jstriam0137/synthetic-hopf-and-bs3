{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveNormalize where

-- The physical Hopf map in the last slot generates the entire
-- seventh stem. Read σ as a multiple of that map and precompose
-- the chosen Toda value by the corresponding degree.

open import Cubical.Foundations.Prelude

private module EighteenTwelveHopfBracket where
  -- A specified value of ⟨σ₁₂, ν₁₉, h⟩. The right nullhomotopy
  -- comes from action cancellation. The left one descends to S¹¹
  -- after subtracting its Whitehead square. The residual ambiguity
  -- is exactly the product excluded in EighteenElevenPre.

  private module AdjustedComposite where
    -- Subtract an unstable obstruction before choosing a contraction
    -- of the suspended composite. This requires a specified track of
    -- the suspended obstruction and only the equality of the two
    -- unstable homotopy classes.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Susp using (suspFun∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (∙Π; -Π; ∙Π-rCancel; ∙Π-lUnit; ∙Π-rUnit)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isHom-suspMap)
    open import HopfLiftDesuspension using (suspend-composite-at)
    open import SuspendedClasses using (normalize)
    import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.GroupoidLaws using (rCancel)
    open ST using (∣_∣₂)

    module At {n k : ℕ} {Y : Pointed₀} (f : S₊∙ (suc k) →∙ Y) (g : S₊∙ (suc n) →∙ S₊∙ (suc k))
        (w : S₊∙ (suc n) →∙ Y) (p : suspMap n w ≡ const∙ _ _)
        (q : ∣ f ∘∙ g ∣₂ ≡ ∣ w ∣₂) where
      d = ∙Π (f ∘∙ g) (-Π w)
      private
        abstract
          minus : suspMap n (-Π w) ≡ const∙ _ _
          minus = sym (∙Π-lUnit (suspMap n (-Π w)))
            ∙ cong (λ z → ∙Π z (suspMap n (-Π w))) (sym p)
            ∙ sym (isHom-suspMap n w (-Π w)) ∙ cong (suspMap n) (∙Π-rCancel w)
            ∙ ΣPathP (funExt (λ
              { Cubical.HITs.Susp.north → refl
              ; Cubical.HITs.Susp.south → refl
              ; (Cubical.HITs.Susp.merid _ i) j → rCancel (Cubical.HITs.Susp.merid (pt Y)) j i }) , refl)

          identity : (f : S₊∙ (suc n) →∙ Y) →
            suspFun∙ (fst (idfun∙ Y)) ∘∙ suspFun∙ (fst f) ≡ suspFun∙ (fst f)
          identity f = ΣPathP (funExt (λ
            { Cubical.HITs.Susp.north → refl
            ; Cubical.HITs.Susp.south → refl
            ; (Cubical.HITs.Susp.merid x i) → refl }) , sym (Cubical.Foundations.GroupoidLaws.rUnit refl))

      abstract
        adjust : suspMap k f ∘∙ suspMap n g ≡ suspFun∙ (fst (idfun∙ Y)) ∘∙ suspFun∙ (fst d)
        adjust = sym (suspend-composite-at k n f g) ∙ sym (∙Π-rUnit (suspMap n (f ∘∙ g)))
          ∙ cong (∙Π (suspMap n (f ∘∙ g))) (sym minus) ∙ sym (isHom-suspMap n (f ∘∙ g) (-Π w))
          ∙ sym (normalize n d) ∙ sym (identity d)

        left : T.∥ idfun∙ Y ∘∙ d ≡ const∙ _ _ ∥₁
        left = T.map {A = f ∘∙ g ≡ w} {B = idfun∙ Y ∘∙ d ≡ const∙ _ _}
          (λ r → ∘∙-idʳ d ∙ cong (λ u → ∙Π u (-Π w)) r ∙ ∙Π-rCancel w)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = f ∘∙ g} {b = w}) q)

  private module EighteenElevenPre where
    -- The only possible indeterminacy at S¹¹ is the short μ-axis.
    -- It survives stabilization while every ζσ vanishes there.

    private module SeventhAtEleven where
      -- The only possible indeterminacy at S¹¹ is the short μ-axis.
      -- It survives stabilization while every ζσ vanishes there.
      open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
      open import Cubical.Foundations.Equiv using (invEq)
      open import Cubical.Data.Int.Base using (pos)
      open import Cubical.Foundations.HLevels using (isPropΠ)
      import Cubical.Data.Sum.Base as Sum
      import Cubical.Data.Empty as Empty
      open import Cubical.HITs.Sn.Base using (S₊∙)
      import Cubical.HITs.PropositionalTruncation as T
      import Cubical.HITs.SetTruncation as ST
      open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
      open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
      open import Cubical.Algebra.Group.Base using (GroupStr)
      open import Cubical.Algebra.Group.Morphisms
      open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
      open import StemSeven.Cyclic120 using (module Chart)
      open import StemThree.TwoPrimaryReadout using (multiply)
      open import StableStems.Range using (module Stem)
      open import SuspensionComposition using (iterate; raise)
      open import SpectrumDescent using (outer)
      open import SuspensionThrough using (split; from-below)
      open import NuStarSuspension using (compare)

      open import Cubical.Data.Sum.Base using (_⊎_)
      open import Cubical.Relation.Nullary using (¬_)
      open import Cubical.Data.Unit using (tt)
      open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
      open import ThreeByThree using (Period)
      import IndexedSuspensions as I
      import RightSuspension
      import StemSeven.EtaPre as Pre
      open IsGroupHom
      open ST using (∣_∣₂)

      module At (s : S₊∙ 15 →∙ S₊∙ 8) where
        σ = Stem.suspend 7 (suspMap 14 s)
        h = σ 12
        σ₅₇ = raise 14 7 49 s
        module A = RightSuspension.Along 20 27 10 h
        X₉ = π'Gr 26 (S₊∙ 9)
        X₁₁ = π'Gr 28 (S₊∙ 11)
        L = π'Gr 21 (S₊∙ 11)
        Q = A.by
        E₁₁ = suspMapπ'Hom {A = S₊∙ 11} 21
        module X = GroupStr (snd X₁₁)
        up = outer 27 10 35
        late = iterate 26 8 37
        pair = iterate 26 8 2

        abstract
          mark : suspMap 62 (raise 27 20 35 h) ≡ σ₅₇
          mark = I.Maps.unpack 63 56 (suspMap 62 (raise 27 20 35 h)) σ₅₇
            (cong (λ u → I.Maps.pack 63 56 (raise 27 20 36 u))
              (I.Maps.unpack 27 20 h (raise 14 7 13 s) (from-below 7 12 s))
              ∙ sym (I.combine 14 7 13 36 s))

          through : (x : fst X₉) → fst late x ≡ fst up (fst pair x)
          through x = I.Classes.unpack 63 45 (fst late x) (fst up (fst pair x))
            (split 26 8 2 35 x ∙ compare 27 10 35 (fst pair x))

        module Given (e : GroupEquiv (ℤGroup/ 240) (Stem.G 7 14))
          (one : fst (fst e) (1 , tt) ≡ ∣ σ 14 ∣₂)
          (ζσ : (x : π' 57 (S₊∙ 46)) → ST.map (_∘∙ σ₅₇) x ≡ 1π' 64)
          (x : fst X₉) (live : ¬ isInKer late x)
          (before : (u : fst L) → T.∥ Period 63 X₁₁ (fst Q u) ⊎
            (pos 63 ℤ[ X₁₁ ]· fst Q u ≡ fst pair x) ∥₁)
          (eight : (v : fst X₁₁) → Period 8 X₁₁ v) where
          private
            abstract
              stable : (u : fst L) → isInKer up (fst Q u)
              stable u = A.natural 35 u ∙ cong (λ z → ST.map (_∘∙ z) (fst (outer 20 10 35) u)) mark
                ∙ ζσ (fst (outer 20 10 35) u)

              small : (u : fst L) → Period 63 X₁₁ (fst Q u)
              small u = T.rec (X.is-set _ _) (Sum.rec (λ q → q) (λ q → Empty.rec (live
                (through x ∙ cong (fst up) (sym q)
                  ∙ homPresℤ· up (fst Q u) (pos 63)
                  ∙ cong (pos 63 ℤ[ Stem.G 18 26 ]·_) (stable u)
                  ∙ rUnitℤ· (Stem.G 18 26) (pos 63))))) (before u)
              low : (u : fst L) → isInKer Q u
              low u = let v = fst Q u in sym (X.·IdR v) ∙ cong (v X.·_) (sym (small u))
                ∙ multiply X₁₁ v 8 8 ∙ cong (pos 8 ℤ[ X₁₁ ]·_) (eight v) ∙ rUnitℤ· X₁₁ (pos 8)

            G = Stem.G 7 14
            module C = Chart 239 G e using (generates)

            abstract
              point : (u : fst L) (z : fst G) → ST.rec ST.squash₂ (λ f → fst (π'∘∙Hom 29 f) z)
                (fst E₁₁ u) ≡ 1π' 30
              point = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ f z →
                let n = fst (invEq (fst e) z)
                    p = π'∘∙Hom 29 (suspMap 21 f)
                    v = ∣ σ 14 ∣₂
                in cong (fst p) (sym (C.generates z) ∙ cong (pos n ℤ[ G ]·_) one)
                  ∙ homPresℤ· p v (pos n) ∙ cong (pos n ℤ[ π'Gr 29 (S₊∙ 12) ]·_)
                    (sym (A.natural 1 ∣ f ∣₂) ∙ cong (fst (outer 27 10 1)) (low ∣ f ∣₂) ∙ pres1 (snd (outer 27 10 1)))
                  ∙ rUnitℤ· (π'Gr 29 (S₊∙ 12)) (pos n)

          abstract
            kill : (a : S₊∙ 29 →∙ S₊∙ 22) (u : fst L) →
              isInKer (Pre.With.At.by a (S₊∙ 12)) (fst E₁₁ u)
            kill a = ST.elim (λ _ → ST.isSetPathImplicit) λ f → point ∣ f ∣₂ ∣ suspMap 28 a ∣₂

    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
    open import NuStarPrimary using (module P)
    open import EighteenElevenReading using (before)
    open import EighteenTenElevenIntegral using (eight)
    open import EighteenSigmaZero using (ζσ)
    import EighteenSevenEta as S

    import HopfWitnesses as W
    open IsGroupHom

    private
      module A = SeventhAtEleven.At W.σ using (module Given)
      module B = A.Given (seventh-stem 14) (seventh-stem-at-one 14) ζσ (fst S.double S.y)
        (λ p → S.detected (cong (fst P.binary) p ∙ pres1 (snd P.binary))) before eight
    open B public using (kill)

  private module ReducedLeftBracket where
    -- The first composite need only be the suspension of a null
    -- class after a fixed adjustment upstairs. The adjustment drops
    -- out when comparing two choices.
    open import Cubical.Foundations.GroupoidLaws using (symDistr; assoc; lUnit; lCancel)
    open import Cubical.Foundations.Pointed
    import Cubical.Foundations.HLevels
    import Cubical.Data.Sigma
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Susp using (Susp∙; suspFun∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    import HigherStems.TodaNullVariation as V
    import DiagonalNull
    import HigherStems.Toda as Toda
    import StemSeven.EtaPre as Pre
    open ST using (∣_∣₂)
    open IsGroupHom

    private
      cancel : {X : Type₀} {a b d : X} (s : a ≡ b) (p q : b ≡ d) →
        sym (s ∙ p) ∙ s ∙ q ≡ sym p ∙ q
      cancel s p q = cong (_∙ s ∙ q) (symDistr s p) ∙ sym (assoc _ _ _)
        ∙ cong (sym p ∙_) (assoc _ _ _ ∙ cong (_∙ q) (lCancel s) ∙ sym (lUnit q))

    module At {n m : ℕ} {Y Z : Pointed₀}
        (F : Y →∙ Susp∙ (typ Z)) (G : S₊∙ (suc (suc n)) →∙ Y)
        (h : S₊∙ (suc m) →∙ S₊∙ (suc (suc n)))
        (d : S₊∙ (suc n) →∙ Z)
        (s : F ∘∙ G ≡ suspFun∙ (fst (idfun∙ Z)) ∘∙ suspFun∙ (fst d)) where
      f = idfun∙ Z
      g = d
      module B = Toda.Bracket F G h
      module A = V.Adjunct (S₊∙ (suc n)) Z
      D = π'Gr (suc (suc n)) (Susp∙ (typ Z))
      C = π'Gr (suc m) (Susp∙ (typ Z))
      E = suspMapπ'Hom {A = Z} (suc n)
      pre = Pre.With.At.by h (Susp∙ (typ Z))

      module With (kill : (u : fst (π'Gr (suc n) Z)) → isInKer pre (fst E u))
          (left : T.∥ f ∘∙ g ≡ const∙ _ _ ∥₁) where
        private
          module R = V.For F G h using (left-difference; left-variation)
          v : (f ∘∙ g ≡ const∙ _ _) → B.RightNull → B.Candidate
          v p q = B.from-choices (s ∙ DiagonalNull.lift f g p , q)

          abstract
            same : (p r : f ∘∙ g ≡ const∙ _ _) (q : B.RightNull) → v p q ≡ v r q
            same p r q = Cubical.Data.Sigma.Σ≡Prop (λ _ → T.squash₁)
              (R.left-variation (s ∙ DiagonalNull.lift f g p) (s ∙ DiagonalNull.lift f g r) q
                (cong ∣_∣₂ (cong (R.left-difference (s ∙ DiagonalNull.lift f g p) (s ∙ DiagonalNull.lift f g r) ∘∙_)
                   (Pre.With.to-normal h))
                 ∙ cong (fst pre) (cong ∣_∣₂ (cong (V.Adjunct.map (S₊∙ (suc (suc n))) (Susp∙ (typ Z)))
                     (cancel s (DiagonalNull.lift f g p) (DiagonalNull.lift f g r))
                   ∙ DiagonalNull.Pair.difference f g p r))
                 ∙ presinv (snd pre) (fst E u) ∙ cong (GroupStr.inv (snd C)) (kill u)
                 ∙ GroupTheory.inv1g C))
              where
              u : fst (π'Gr (suc n) Z)
              u = ∣ A.map (sym p ∙ r) ∣₂

            set : isSet B.Candidate
            set = Cubical.Foundations.HLevels.isSetΣ ST.squash₂ (λ _ → isProp→isSet T.squash₁)

        choose : ST.∥ B.RightNull ∥₂ → B.Candidate
        choose = ST.rec set (λ q → T.rec→Set set (λ p → v p q) (λ p r → same p r q) left)

  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.Data.Sum.Base as Sum
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import LowProducts using (ν)
  open import TenthSuspensions using (A; module Eleven)
  import TenthDetection
  import NullHopf
  import MarkedNullHopf
  import ActionProductTrack as H
  import StemSeven.EtaPre as Pre
  import WhiteheadContraction

  module Before = EighteenElevenPre
  import HigherStems.Toda as Br
  open ST using (∣_∣₂)

  last = suspMap 27 H.penultimate
  module B = Br.Bracket (σ 3) (ν 14) last
  private
    module W = WhiteheadContraction.At 9 9 (idfun∙ (S₊∙ 11)) (idfun∙ (S₊∙ 11)) using (contraction)
    abstract
      first : ∣ σ 2 ∘∙ ν 13 ∣₂ ≡ Eleven.square
      first = sym NullHopf.at-eleven ∙ Sum.rec
        (λ r → Empty.rec (Eleven.nonzero (sym TenthDetection.Whitehead.eleven
          ∙ cong (pos 3 ℤ[ A 11 ]·_) r ∙ rUnitℤ· (A 11) (pos 3)))) (λ q → q)
        (Eleven.kernel _ (NullHopf.stable ∙ MarkedNullHopf.full))

      right : B.RightNull
      right = cong (ν 14 ∘∙_) (sym (Pre.With.to-normal H.penultimate)) ∙ H.right

    module J = AdjustedComposite.At (σ 2) (ν 13) Eleven.w W.contraction first using (adjust; d; left)
    module K = ReducedLeftBracket.At (σ 3) (ν 14) last J.d J.adjust

  abstract
    chosen : B.Candidate
    chosen = K.With.choose (Before.kill last) J.left ∣ right ∣₂

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (congSuspEquiv)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Iso)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.JamesJoin using (up; Suspⁿ)
open import JoinInterchange using (normalize-many)
open import JoinCompositionClass using (mark-path)
open import SuspendedDouble using (compose-up)
open import StableStems.Range using (module Stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν)
open import SuspensionComposition using (module Along)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import MarkedNullHopf using (module PrimitiveMark)
open EighteenTwelveHopfBracket using (last; chosen)
import EighteenBinaryBounds
import ActionProductTrack as H
import StemSeven.EtaPre as Pre
import HigherStems.Toda as Br
import HigherStems.TodaNaturality as Natural
import TodaTailMultiple
open ST using (∣_∣₂)

module B = Br.Bracket (σ 3) (ν 14) (σ 13)
private
  G = Stem.G 7 13
  A = EighteenBinaryBounds.A 12
  carry : {X : Type₀} (k : ℕ) → X ≃ X → Suspⁿ k X ≃ Suspⁿ k X
  carry zero e = e
  carry (suc k) e = congSuspEquiv (carry k e)
  e : S₊∙ 22 ≃∙ S₊∙ 22
  e = carry 10 H.d , refl
  p = ≃∙map e
  i = Stem.stabilize 7 13
  l = π'Iso 28 e
  chart = compGroupEquiv (fst PrimitiveMark.at-nine) (compGroupEquiv i l)
  module C = Chart 239 G chart using (generates; generator)
  k = fst (invEq (fst chart) ∣ σ 13 ∣₂)
  module N = TodaTailMultiple.On (σ 3) (ν 14) last k using (module Q; module Take; scale)
  module L = Natural.SameRightClass (σ 3) (ν 14) (last ∘∙ degree 28 k) (σ 13) using (member)

  abstract
    mark : C.generator ≡ ∣ last ∣₂
    mark = cong (fst (fst l))
      (cong (fst (fst i)) (snd PrimitiveMark.at-nine)
        ∙ Stem.on-representative 7 (suspMap 14 H.p) 13
        ∙ cong ∣_∣₂ (sym (normalize-many 14 7 14 H.p)))
      ∙ mark-path 27 19 (p ∘∙ Along.ordinary 14 7 14 H.p) H.last
        (sym (compose-up 10 (fst H.d) (up 4 (fst H.p))) ∙ cong (up 10) (sym (funExt H.orientation)))
      ∙ cong ∣_∣₂ (Pre.With.to-normal H.penultimate)

    read : ∣ last ∘∙ degree 28 k ∣₂ ≡ ∣ σ 13 ∣₂
    read = source-degree 28 k last ∙ cong (pos k ℤ[ G ]·_) (sym mark) ∙ C.generates ∣ σ 13 ∣₂

abstract
  value : B.Candidate
  value = pos k ℤ[ A ]· fst chosen ,
    L.member read _ (subst N.Q.B.K.Member (N.scale (fst chosen))
      (N.Take.member (fst chosen) (snd chosen)))
