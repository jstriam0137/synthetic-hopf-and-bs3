{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthRimTransfer where

-- Compare the two readings of the same corrected bracket.
-- Its Moore reading is nonzero, but its realization becomes a
-- multiple of three on S⁷.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import ThreeByThree using (send; Period)

private module TodaCorrection where
  -- A left composite need not vanish before passage to a quotient.
  -- If it can be cancelled by a second term of the same exponent, take
  -- the bracket on a wedge. Every map killing the correction then reads
  -- an ordinary bracket, with the original middle letter.
  open import Cubical.Foundations.GroupoidLaws
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; ∨→∙)
  open import Cubical.HITs.Pushout.Base using (inl; inr; push)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import HigherStems.TodaNullVariation using (module SameLeftClass)
  import HigherStems.Toda as Toda
  import HigherStems.TodaNaturality as Natural
  import SphericalWedge
  import TodaFirstFactor
  import TodaFixedRight
  open import HigherStems.SuspendedDegree using (suspended-source-degree)
  open IsGroupHom

  private
    abstract
      cancel : {A : Type₀} {a b c d : A} (p : a ≡ c) (q : b ≡ c) (r : c ≡ d) →
        p ∙ sym q ≡ (p ∙ r) ∙ sym (q ∙ r)
      cancel p q r = cong (p ∙_) (lUnit _ ∙ cong (_∙ sym q) (sym (rCancel r))
        ∙ sym (assoc r (sym r) (sym q)) ∙ cong (r ∙_) (sym (symDistr q r)))
        ∙ assoc p r _

  module Pair {A B Y : Pointed₀} (x : A →∙ Y) (t : B →∙ Y) where
    W = A ⋁∙ₗ B
    f = ∨→∙ x t
    first : W →∙ A
    first = ∨→∙ (idfun∙ A) (const∙ B A)

    private
      abstract
        after : {C Z : Pointed₀} (k : C →∙ Z) (u : A →∙ C) (v : B →∙ C) →
          k ∘∙ ∨→∙ u v ≡ ∨→∙ (k ∘∙ u) (k ∘∙ v)
        after k u v = ΣPathP (funExt eq , refl)
          where
          eq : (w : typ W) → fst k (fst (∨→∙ u v) w) ≡ fst (∨→∙ (k ∘∙ u) (k ∘∙ v)) w
          eq (inl _) = refl
          eq (inr _) = refl
          eq (push _ i) j = (cong-∙ (fst k) (snd u) (sym (snd v))
            ∙ cancel (cong (fst k) (snd u)) (cong (fst k) (snd v)) (snd k)) j i

        project : {Z : Pointed₀} (v : A →∙ Z) →
          ∨→∙ v (const∙ B Z) ≡ v ∘∙ first
        project v = sym (after v (idfun∙ A) (const∙ B A) ∙
          cong₂ ∨→∙ (∘∙-idˡ v) (snd (post∘∙ B v)))

    abstract
      forget : {Z : Pointed₀} (k : Y →∙ Z) → ∣ k ∘∙ t ∣₂ ≡ ∣ const∙ B Z ∣₂ →
        ∣ k ∘∙ f ∣₂ ≡ ∣ (k ∘∙ x) ∘∙ first ∣₂
      forget k p = cong ∣_∣₂ (after k x t) ∙ cong (S.map (∨→∙ (k ∘∙ x))) p
        ∙ cong ∣_∣₂ (project _)

    module At (n p : ℕ) (a : S₊∙ (suc (suc n)) →∙ A)
        (b : S₊∙ (suc (suc n)) →∙ B) where
      module Sum = SphericalWedge.Sum (suc n) a b using (add; factors; l; r)
      g = Sum.add
      d = degree (suc n) p
      module R = Toda.Bracket f g d using (Candidate; Classes; Member; from-null-classes)
      private
        H = π'Gr (suc n) W
        module P = GroupStr (snd H)
        s = Torsion.scale H (π'-comm n {A = W}) p
        module U = GroupStr (snd (π'Gr (suc n) A))
        module V = GroupStr (snd (π'Gr (suc n) Y))

        abstract
          right : Period p (π'Gr (suc n) A) ∣ a ∣₂ →
            Period p (π'Gr (suc n) B) ∣ b ∣₂ → ∣ g ∘∙ d ∣₂ ≡ 1π' _
          right u v = source-degree (suc n) p g ∙ pres· (snd s) _ _
            ∙ cong₂ P._·_ (send {n = p} (π'∘∙Hom (suc n) Sum.l) _ u)
              (send {n = p} (π'∘∙Hom (suc n) Sum.r) _ v) ∙ P.·IdR _

          projects : ∣ first ∘∙ g ∣₂ ≡ ∣ a ∣₂
          projects = Sum.factors (idfun∙ A) (const∙ B A)
            ∙ cong₂ U._·_ (cong ∣_∣₂ (∘∙-idʳ a)) (cong ∣_∣₂ (ΣPathP (refl , sym (rUnit refl))))
            ∙ U.·IdR _

      abstract
        obtain : Period p (π'Gr (suc n) A) ∣ a ∣₂ →
          Period p (π'Gr (suc n) B) ∣ b ∣₂ →
          ∣ x ∘∙ a ∣₂ V.· ∣ t ∘∙ b ∣₂ ≡ V.1g → T.∥ R.Candidate ∥₁
        obtain u v k = R.from-null-classes (Sum.factors x t ∙ k) (right u v)

      module Read {Z : Pointed₀} (k : Y →∙ Z) (v : A →∙ Z) where
        value = π'∘∙Hom (suc (suc n)) k
        module Br = Toda.Bracket v a d using (Member)
        private
          module L = Natural.Post k f g d using (member)
          module P₀ = SameLeftClass (k ∘∙ f) (v ∘∙ first) g d using (member)
          module F = TodaFirstFactor.At v first g d using (include)
        abstract
          member : ∣ k ∘∙ t ∣₂ ≡ ∣ const∙ B Z ∣₂ → ∣ k ∘∙ x ∣₂ ≡ ∣ v ∣₂ →
            (z : R.Classes) → R.Member z → Br.Member (fst value z)
          member small mark z h = T.rec T.squash₁ (λ e →
            subst (λ u → Toda.Bracket.Member v u d (fst value z)) e
              (F.include _ (P₀.member (forget k small ∙ cong (S.map (_∘∙ first)) mark)
                _ (L.member z h))))
            (Iso.fun S.PathIdTrunc₀Iso projects)

  -- If the last degree annihilates the target group, postcomposition
  -- is onto the set of bracket values as soon as the source bracket
  -- exists. Only the left nullhomotopy has to be changed.
  module Post {n : ℕ} {A X Y : Pointed₀} (v : X →∙ Y) (f : A →∙ X)
      (a : S₊∙ (suc n) →∙ A) (p : ℕ) where
    d = degree n p
    module L = Toda.Bracket f a d using (Classes; LeftNull; Member; value)
    module R = Toda.Bracket (v ∘∙ f) a d using (Member)
    post = π'∘∙Hom (suc n) v
    G = π'Gr (suc n) Y
    private
      module N = Natural.Post v f a d using (left-null; value-natural)
      module D = TodaFixedRight.At (v ∘∙ f) a d using (difference; pre)
      module H = GroupStr (snd G)
      abstract
        times : (x : fst G) → fst D.pre x ≡ pos p ℤ[ G ]· x
        times = S.elim (λ _ → S.isSetPathImplicit) (suspended-source-degree n p)

    abstract
      pull : ((x : fst G) → Period p G x) → T.∥ L.LeftNull ∥₁ →
        (x : fst G) → R.Member x →
        T.∥ Σ[ y ∈ L.Classes ] Σ[ _ ∈ L.Member y ] fst post y ≡ x ∥₁
      pull killed l x h = T.map2 (λ { t ((r , q) , e) →
        let w , b = D.difference (N.left-null t) r q in
          L.value (t , q) , T.∣ (t , q) , refl ∣₁ , N.value-natural (t , q)
            ∙ sym (H.·IdL _) ∙ cong (H._· _) (sym (times w ∙ killed w)) ∙ b ∙ e }) l h

open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open IsGroupHom
open import Cubical.HITs.Susp using (north)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import IteratedReadout using (module J; up; up⁴)
open import FifthRimMoore using (module Via; Y; Z; letter)
open import FifthMooreDescent using (H; G; W; r)
open import RimRetraction using (fold)
open import RelativeMultiple using (Killed)
open import HigherStems.ScalarComposition using (degree)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
import HigherStems.Toda as Toda

import TodaNullFirst
import FifthRimRealization as Real
import FifthMooreDescent as Read

module R = Real.Degree 20
module X = GroupStr (snd W)
module D = GroupStr (snd (π'Gr 19 Y))
module U = GroupStr (snd R.U)
Seventh = R.U
E² = R.E²
Middle = S₊∙ 20 →∙ S₊∙ 17
First = S₊∙ 17 →∙ S₊∙ 10
Bottom = S₊∙ 17 →∙ Y
Adjust = S₊∙ 10 →∙ Y
Small = S₊∙ 20 →∙ S₊∙ 10
post = π'∘∙Hom 20 letter
d = degree 19 3
Witness = Σ[ y ∈ fst H ] (¬ Period 8 H y) ×
  T.∥ Σ[ v ∈ fst Seventh ] pos 3 ℤ[ Seventh ]· v ≡ fst E² y ∥₁

module At (a : Middle) (f : First) where
  module L = Toda.Bracket f a d
  Detects = (x : L.Classes) → L.Member x → ¬ isInKer post x
  module Given (base : fold north ≡ north)
      (three : Killed 3 G)
      (descends : (x : fst W) → Period 8 H (fst r x) → isInKer (Via.At.w base 19) x)
      (low : Period 3 (π'Gr 19 (S₊∙ 17)) ∣ a ∣₂)
      (left : T.∥ L.LeftNull ∥₁) (live : Detects) where
    private
      module A = Via base
      module B = TodaCorrection.Post letter f a 3
    module N = TodaNullFirst.Degree (const∙ (S₊∙ 17) Real.Z) a 3 using (divides)
    module On (x : Bottom) (t : Adjust) (z : Small)
        (hit : ∣ A.detect ∘∙ x ∣₂ ≡ ∣ letter ∘∙ f ∣₂)
        (miss : ∣ A.detect ∘∙ t ∣₂ ≡ 1π' 10)
        (null : ∣ Real.read ∘∙ x ∣₂ ≡ 1π' 17)
        (zero : ∣ Real.read ∘∙ t ∣₂ ≡ 1π' 10) where
      private module P = TodaCorrection.Pair.At x t 18 3 a z
      module Q = P.Read A.detect (letter ∘∙ f) using (member)
      module S₀ = P.Read Real.read (const∙ (S₊∙ 17) Real.Z) using (member)

      abstract
        nonzero : (w : fst W) → P.R.Member w → ¬ Period 8 H (fst r w)
        nonzero w h e = T.rec Empty.isProp⊥ (λ { (v , k , p) → live v k (p ∙ descends w e) })
          (B.pull three left _ (Q.member miss hit w h))

        divides : (w : fst W) → P.R.Member w →
          T.∥ Σ[ v ∈ fst Seventh ] pos 3 ℤ[ Seventh ]· v ≡ fst E² (fst r w) ∥₁
        divides w h = T.map (λ { (v , p) → fst k v , sym (homPresℤ· k v (pos 3))
          ∙ cong (fst k) p ∙ R.formula w })
          (N.divides refl _ (S₀.member zero null w h))
          where
          k : GroupHom (π'Gr 20 Real.Z) Seventh
          k = up⁴ (S₊∙ 7) 20

        obtain : Period 3 (π'Gr 19 (S₊∙ 10)) ∣ z ∣₂ →
          ∣ x ∘∙ a ∣₂ D.· ∣ t ∘∙ z ∣₂ ≡ D.1g → T.∥ Witness ∥₁
        obtain per e = T.map (λ { (w , h) → fst r w , nonzero w h , divides w h })
          (P.obtain low per e)
