{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentyBoundaryFactor where

-- The James boundary of the bottom generator factors through 3ν₁₈.
-- The critical suspension distinguishes zero and W₁₁ constructively.
-- Both possibilities give an actual first map into the James fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module BoundaryTodaHopf where
  -- Transport the boundary Toda construction through both adjunctions.
  -- A factorization of the bottom boundary and vanishing of the two
  -- variations give an actual Hopf lift of E²α.

  private module BoundaryTodaChoice where
    -- A partially specified Toda bracket in a fibre sequence descends
    -- through any homomorphism killing its two constrained variations.
    -- The left variation ranges over ker d.

    private module BoundaryTodaFactor where
      -- A factorization of the boundary through v g gives a specified
      -- left nullhomotopy in the Toda bracket of projection v, g, α.
      -- The resulting class lifts u α. Changing the factorization changes
      -- the left track only by a class killed by d.
      open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
      open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
      open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit; lCancel; assoc)
      open import Cubical.Foundations.Path using (Square→compPath; compPathr-cancel)
      open import Cubical.Data.Sigma using (ΣPathP)
      open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙)
      open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
      open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection; boundary)
      open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
      open import LowMooreAdjoint using (up)
      import HigherStems.Toda as Toda
      import HigherStems.TodaNullVariation as Variation

      module At {B C D Y : Pointed₀} (d : D →∙ Y) (u : B →∙ Ω Y)
        (v : C →∙ fiber∙ d) (g : B →∙ C) where
        private module F = BoundaryFiber d using (projection-boundary-null; projection-point)
        f = projection d ∘∙ v
        z = boundary d ∘∙ u
        Factor = v ∘∙ g ≡ z
        Null = f ∘∙ g ≡ const∙ B D

        private
          close : projection d ∘∙ z ≡ const∙ B D
          close = sym (∘∙-assoc (projection d) (boundary d) u)
            ∙ cong (_∘∙ u) F.projection-boundary-null ∙ ΣPathP (refl , sym (rUnit refl))

        left : Factor → Null
        left p = ∘∙-assoc (projection d) v g ∙ cong (projection d ∘∙_) p ∙ close

        private
          eval : typ B → (B →∙ D) → typ D
          eval x y = fst y x
          path : (p : Factor) (x : typ B) → fst v (fst g x) ≡ fst z x
          path p x = λ i → fst (p i) x

          abstract
            closed : (x : typ B) → cong (eval x) close ≡ refl
            closed x = cong-∙ (eval x) (sym (∘∙-assoc (projection d) (boundary d) u))
                (cong (_∘∙ u) F.projection-boundary-null ∙ ΣPathP (refl , sym (rUnit refl)))
              ∙ sym (lUnit _) ∙ cong-∙ (eval x) (cong (_∘∙ u) F.projection-boundary-null)
                (ΣPathP (refl , sym (rUnit refl))) ∙ sym (rUnit refl)

            run : (p : Factor) (x : typ B) → cong (eval x) (left p) ≡ cong fst (path p x)
            run p x = cong-∙ (eval x) (∘∙-assoc (projection d) v g)
                (cong (projection d ∘∙_) p ∙ close)
              ∙ sym (lUnit _) ∙ cong-∙ (eval x) (cong (projection d ∘∙_) p) close
              ∙ cong (cong fst (path p x) ∙_) (closed x) ∙ sym (rUnit _)

            invisible : (x : typ B) (r : fst z x ≡ fst z x) →
              cong (fst d) (cong fst r) ≡ refl
            invisible x r = sym (compPathr-cancel (sym b) w)
              ∙ cong (_∙ sym b) (Square→compPath (λ i j → snd (r i) j)
                ∙ sym (rUnit b) ∙ lUnit b)
              ∙ compPathr-cancel (sym b) refl
              where
              b : fst d (pt D) ≡ pt Y
              b = snd (fst z x)
              w : fst d (pt D) ≡ fst d (pt D)
              w = cong (fst d) (cong fst r)

            delta : (p p′ : Factor) (x : typ B) → cong (fst d) (cong (eval x) (sym (left p) ∙ left p′)) ≡ refl
            delta p p′ x = cong (cong (fst d)) (cong-∙ (eval x) (sym (left p)) (left p′)
              ∙ cong₂ _∙_ (cong sym (run p x)) (run p′ x)
              ∙ sym (cong-∙ fst (sym (path p x)) (path p′ x)))
              ∙ invisible x (sym (path p x) ∙ path p′ x)

        module U = Variation.Adjunct B D using (map)
        abstract
          difference : (p p′ : Factor) →
            d ∘∙ U.map (sym (left p) ∙ left p′) ≡ const∙ _ _
          difference p p′ = constantPointed≡ _ (funExt (λ x → change x ∙ snd d))
            where
            change : (x : Susp (typ B)) →
              fst d (fst (U.map (sym (left p) ∙ left p′)) x) ≡ fst d (pt D)
            change north = refl
            change south = refl
            change (merid x i) j = delta p p′ x j i

        module On {A : Pointed₀} (α : A →∙ B) where
          module V = Toda.Bracket f g α
          private
            abstract
              image-loop : (p : Factor) (q : V.RightNull) (x : typ A) →
                fst (Ω→ d) (V.loop (left p) q x) ≡ fst u (fst α x)
              image-loop p q x = cong (fst (Ω→ d))
                (cong (λ e → sym e ∙ cong (fst f) r ∙ snd f) (run p (fst α x))
                  ∙ cong (sym (cong fst w) ∙_) (cong (cong (fst f) r ∙_) (sym (rUnit (cong fst (snd v))))
                    ∙ sym (cong-∙ fst (cong (fst v) r) (snd v)))
                  ∙ sym (cong-∙ fst (sym w) (cong (fst v) r ∙ snd v)))
                ∙ F.projection-point (fst u (fst α x) , sym w ∙ cong (fst v) r ∙ snd v)
                where
                w : fst v (fst g (fst α x)) ≡ fst z (fst α x)
                w = path p (fst α x)
                r : fst g (fst α x) ≡ pt C
                r = λ i → fst (q i) x

          abstract
            image : isHomogeneous Y → (p : Factor) (q : V.RightNull) →
              d ∘∙ V.representative (left p) q ≡ up (u ∘∙ α)
            image hom p q = →∙Homogeneous≡ hom (funExt point)
              where
              point : (x : Susp (typ A)) →
                fst d (fst (V.representative (left p) q) x) ≡ fst (up (u ∘∙ α)) x
              point north = snd d
              point south = snd d
              point (merid x i) j =
                (doubleCompPath-filler (sym (snd d)) (cong (fst d) (V.loop (left p) q x)) (snd d)
                  ▷ image-loop p q x) j i

    private module TodaTrackPeriod where
      -- A Toda bracket observed modulo its right indeterminacy inherits
      -- every period of its last map, with the left track fixed.
      open import Cubical.Foundations.Isomorphism using (Iso)
      open import Cubical.Data.Nat.Base using (ℕ; suc)
      open import Cubical.Data.Int.Base using (pos)
      open import Cubical.HITs.Sn.Base using (S₊∙)
      open import Cubical.HITs.Susp using (north; south; merid)
      import Cubical.HITs.PropositionalTruncation as T
      import Cubical.HITs.SetTruncation as ST
      open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
      open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
      open import Cubical.Algebra.Group.Morphisms
      open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
      open import HigherStems.ScalarComposition using (degree; source-degree)
      open import HigherStems.SuspendedDegree using (ordinary-source-degree)
      open import ThreeByThree using (Period)
      import HigherStems.Toda as Toda
      import HigherStems.TodaNaturality as Natural
      import TodaTrackObservation
      open ST using (∣_∣₂)
      open IsGroupHom

      module At {n : ℕ} {B C D : Pointed₀} (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B)
        {Y : Group₀} (test : GroupHom (π'Gr (suc n) D) Y)
        (zero : (x : fst (π'Gr (suc n) C)) → isInKer test (fst (π'∘∙Hom (suc n) f) x)) where
        module A = Toda.Bracket f g h
        private
          d = const∙ (S₊∙ (suc n)) B
          module Z = Toda.Bracket f g d using (LeftNull; RightNull; loop; representative)
          module R = TodaTrackObservation.For f g d test zero using (independent)
          q₀ : Z.RightNull
          q₀ = snd (post∘∙ (S₊∙ (suc n)) g)

          abstract
            trivial : (p : Z.LeftNull) → Z.representative p q₀ ≡ const∙ _ _
            trivial p = constantPointed≡ _ (funExt λ
              { north → refl
              ; south → sym l
              ; (merid _ j) → λ i → l (j ∧ ~ i) })
              where
              l : pt D ≡ pt D
              l = Z.loop p q₀ (pt (S₊∙ (suc n)))

        module By (k : ℕ) (u : Period k (π'Gr n B) ∣ h ∣₂) where
          private
            module P = Natural.Pre f g h (degree n k) using (choices; right-null; value-natural)
            module On (e : h ∘∙ degree n k ≡ d) where
              module M = Natural.ReplaceRight f g e using (right-null; value-natural)
              abstract
                run : (p : A.LeftNull) (q : A.RightNull) → Period k Y (fst test (A.value (p , q)))
                run p q = sym (homPresℤ· test (A.value (p , q)) (pos k))
                  ∙ cong (fst test) (sym (ordinary-source-degree n k (A.representative p q))
                    ∙ P.value-natural (p , q) ∙ M.value-natural (P.choices (p , q)))
                  ∙ R.independent p (M.right-null (P.right-null q)) q₀
                  ∙ cong (fst test) (cong ∣_∣₂ (trivial p)) ∙ pres1 (snd test)

          abstract
            period : (p : A.LeftNull) (q : A.RightNull) → Period k Y (fst test (A.value (p , q)))
            period p q = T.rec (GroupStr.is-set (snd Y) _ _) (λ e → On.run e p q)
              (Iso.fun ST.PathIdTrunc₀Iso (source-degree n k h ∙ u))

    open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
    open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
    open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
    open import Cubical.Algebra.Group.Morphisms
    open import LowMooreAdjoint using (S; up; s)

    import TodaTrackObservation

    open import ThreeByThree using (Period)
    open ST using (∣_∣₂)

    module At {B C D Y : Pointed₀} (d : D →∙ Y) (u : B →∙ Ω Y)
      (v : C →∙ fiber∙ d) (g : B →∙ C) where
      module A = BoundaryTodaFactor.At d u v g using (module On; Factor; difference; f; left)

      module On {n : ℕ} (α : S₊∙ (suc n) →∙ B) {Z : Group₀}
        (test : GroupHom (π'Gr (suc n) D) Z)
        (right : (x : fst (π'Gr (suc n) C)) → isInKer test (fst (π'∘∙Hom (suc n) A.f) x))
        (left : (b : S B →∙ D) → d ∘∙ b ≡ const∙ _ _ → isInKer test ∣ b ∘∙ s α ∣₂) where
        module V = A.On α
        module R = TodaTrackObservation.For A.f g α test right using (change; read)
        module G = GroupStr (snd Z)
        Choices = A.Factor × V.V.RightNull
        read : Choices → fst Z
        read (p , q) = R.read (A.left p) q

        abstract
          same : (c c′ : Choices) → read c ≡ read c′
          same (p , q) (p′ , q′) = R.change (A.left p) (A.left p′) q q′
            ∙ cong (G._· read (p′ , q′)) (left _ (A.difference p p′)) ∙ G.·IdL _

        module Given (factor : T.∥ A.Factor ∥₁) (null : T.∥ V.V.RightNull ∥₁) where
          private inhabited = T.map2 _,_ factor null

          value : fst Z
          value = T.rec→Set G.is-set read same inhabited

          abstract
            computes : (c : Choices) → value ≡ read c
            computes c = cong (T.rec→Set G.is-set read same) (T.squash₁ inhabited T.∣ c ∣₁)

            lifted : isHomogeneous Y → T.∥ Σ[ x ∈ fst (π'Gr (suc n) D) ]
              (value ≡ fst test x) × (fst (π'∘∙Hom (suc n) d) x ≡ ∣ up (u ∘∙ α) ∣₂) ∥₁
            lifted hom = T.map (λ { (p , q) → V.V.value (A.left p , q) , computes (p , q)
              , cong ∣_∣₂ (V.image hom p q) }) inhabited

            period : (k : ℕ) → Period k (π'Gr n B) ∣ α ∣₂ → Period k Z value
            period k u = T.rec (G.is-set _ _) (λ { (p , q) →
              subst (Period k Z) (sym (computes (p , q)))
                (TodaTrackPeriod.At.By.period A.f g α test right k u (A.left p) q) }) inhabited

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import LowMooreAdjoint using (S; s; up; down; double-natural; same; natural)
  open import SuspendedClasses using (normalize)
  open import ThreeByThree using (send; Period)
  open import SevenFibreHopf using (module Adj)
  import LoopHopf

  open ST using (∣_∣₂)
  open IsGroupHom

  private
    abstract
      aligned : {X : Pointed₀} (n : ℕ) (f : S₊∙ (suc n) →∙ Ω (S X)) →
        botᵣ {A = X} (suc n) f ≡ up f
      aligned n f = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

  module At (X : Pointed₀) (m : ℕ) where
    B = S₊∙ (suc m)
    Y = S B
    module L = LoopHopf.Between X Y using (module Source; module Target; H; James)
    a : B →∙ Ω (Ω (S Y))
    a = down (down (idfun∙ (S Y)))

    module On (h : L.James) {C : Pointed₀} (v : C →∙ fiber∙ h) (g : B →∙ C) where
      module Q = BoundaryTodaChoice.At h a v g using (module A; module On)
      private
        abstract
          adjoint : (n : ℕ) (x : fst (π'Gr n (Ω (S X)))) →
            fst (L.H h n) (fst (L.Source.up n) x) ≡
            fst (L.Target.up n) (fst (π'∘∙Hom n h) x)
          adjoint n x = cong (fst (compGroupHom (π'∘∙Hom n h) (L.Target.up n)))
            (Iso.ret (fst (L.Source.adj n)) x)

      module Over {n : ℕ} (α : S₊∙ (suc n) →∙ B) where
        A = π'Gr (2 + n) (S X)
        H = L.H h (suc n)
        target = suspMap (suc n) (suspMap n α)
        private
          module Z = GroupStr (snd (π'Gr (2 + n) (S Y)))

          abstract
            reads : (x : fst (π'Gr (suc n) (Ω (S X)))) →
              fst (π'∘∙Hom (suc n) h) x ≡ ∣ up (a ∘∙ α) ∣₂ →
              fst H (fst (L.Source.up (suc n)) x) ≡ ∣ target ∣₂
            reads x e = adjoint (suc n) x ∙ cong (fst (L.Target.up (suc n))) e
              ∙ cong ∣_∣₂ (aligned (suc n) (up (a ∘∙ α))
                ∙ double-natural a α ∙ cong (_∘∙ s (s α)) (same {X = B} (idfun∙ (S Y)))
                ∙ ∘∙-idʳ (s (s α)) ∙ cong s (normalize n α) ∙ normalize (suc n) (suspMap n α))

            after : (b : S B →∙ Ω (S X)) →
              fst (L.Source.up (suc n)) ∣ b ∘∙ s α ∣₂ ≡ ∣ up b ∘∙ target ∣₂
            after b = cong ∣_∣₂ (aligned (suc n) (b ∘∙ s α) ∙ natural b (s α)
              ∙ cong (up b ∘∙_) (cong s (normalize n α) ∙ normalize (suc n) (suspMap n α)))

            before : (b : S B →∙ Ω (S X)) → h ∘∙ b ≡ const∙ _ _ →
              isInKer (L.H h (suc m)) ∣ up b ∣₂
            before b t = cong (fst (L.H h (suc m))) (sym (cong ∣_∣₂ (aligned (suc m) b)))
              ∙ adjoint (suc m) ∣ b ∣₂ ∙ cong (fst (L.Target.up (suc m))) (cong ∣_∣₂ t)
              ∙ pres1 (snd (L.Target.up (suc m)))

        module By (test : GroupHom A A) (keep : (x : fst A) → fst H (fst test x) ≡ fst H x)
          (k : ℕ) (bound : (x : fst (π'Gr (suc n) C)) → Period k (π'Gr (suc n) C) x)
          (kill : (x : fst A) → Period k A x → isInKer test x)
          (low : (b : S Y →∙ S X) → isInKer (L.H h (suc m)) ∣ b ∣₂ →
            isInKer test ∣ b ∘∙ target ∣₂) where
          private
            test′ = compGroupHom (L.Source.up (suc n)) test
            j = π'∘∙Hom (suc n) Q.A.f
            abstract
              right : (x : fst (π'Gr (suc n) C)) → isInKer test′ (fst j x)
              right x = kill _ (send {n = k} (compGroupHom j (L.Source.up (suc n))) x (bound x))

              left : (b : S B →∙ Ω (S X)) → h ∘∙ b ≡ const∙ _ _ →
                isInKer test′ ∣ b ∘∙ s α ∣₂
              left b e = cong (fst test) (after b) ∙ low (up b) (before b e)

          module Given (factor : T.∥ Q.A.Factor ∥₁)
            (null : ∣ g ∘∙ α ∣₂ ≡ ∣ const∙ _ _ ∣₂) where
            private module Chosen = Q.On.Given α test′ right left factor (Iso.fun ST.PathIdTrunc₀Iso null)

            value : fst A
            value = Chosen.value

            abstract
              projection : fst H value ≡ ∣ target ∣₂
              projection = T.rec (Z.is-set _ _) (λ { (x , e , a₀) → cong (fst H) e
                ∙ keep (fst (L.Source.up (suc n)) x) ∙ reads x a₀ })
                (Chosen.lifted (isHomogeneousPath _ _))

              normalized : (P : fst A → Type₀) → ((x : fst A) → isProp (P x)) →
                ((x : fst A) → P (fst test x)) → P value
              normalized P prop holds = T.rec (prop _) (λ { (x , e , _) →
                subst P (sym e) (holds (fst (L.Source.up (suc n)) x)) })
                (Chosen.lifted (isHomogeneousPath _ _))

              period : (r : ℕ) → Period r (π'Gr n B) ∣ α ∣₂ → Period r A value
              period = Chosen.period

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Sum.Base as Sum
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; projection)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import TenthSuspensions using (module Eleven)
open import LowProducts using (ν)
open import ElevenLetterFibre using (James; Agreement; module L)
import TenthDetection
import NullHopf

import ElevenLetterFibre
open ST using (∣_∣₂)
open IsGroupHom

module Q = BoundaryTodaHopf.At (S₊∙ 11) 20
g = ν 13 ∘∙ degree 20 3

abstract
  first : ∣ σ 2 ∘∙ g ∣₂ ≡ Eleven.square
  first = cong ∣_∣₂ (sym (∘∙-assoc (σ 2) (ν 13) (degree 20 3)))
    ∙ source-degree 20 3 (σ 2 ∘∙ ν 13)
    ∙ cong (pos 3 ℤ[ Eleven.G ]·_) (sym NullHopf.at-eleven)
    ∙ TenthDetection.Whitehead.eleven

module Given (h : James) (a : Agreement h) where
  private
    module J = ElevenLetterFibre.On h a using (module RangeOf; j)
    module F = L.With h J.j (λ _ → refl) 20 using (include; project; square)
    z = boundary h ∘∙ Q.a
    e : _ ≃ _
    e = fst F.include , J.RangeOf.comparison 19 20 refl
    v = invEq e ∣ z ∣₂
    read : fst F.include v ≡ ∣ z ∣₂
    read = secEq e ∣ z ∣₂

    abstract
      vanishes : isInKer Eleven.E v
      vanishes = F.square v ∙ cong (fst (L.Source.up 20))
        (cong (fst F.project) read ∙ cong ∣_∣₂ (constantPointed≡ (projection h ∘∙ z) refl))
        ∙ pres1 (snd (L.Source.up 20))

  Factor = Σ[ b ∈ (S₊∙ 18 →∙ fiber∙ h) ] T.∥ b ∘∙ g ≡ z ∥₁

  abstract
    chosen : Factor
    chosen = Sum.rec
      (λ p → const∙ _ _ , Iso.fun ST.PathIdTrunc₀Iso
        (cong ∣_∣₂ (constantPointed≡ _ refl)
          ∙ sym (pres1 (snd F.include)) ∙ cong (fst F.include) (sym p) ∙ read))
      (λ p → J.j ∘∙ σ 2 , Iso.fun ST.PathIdTrunc₀Iso
        (cong ∣_∣₂ (∘∙-assoc J.j (σ 2) g)
          ∙ cong (fst F.include) (first ∙ sym p) ∙ read))
      (Eleven.kernel v vanishes)
