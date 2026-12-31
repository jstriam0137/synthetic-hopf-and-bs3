{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ColumnRange where

-- An integral coordinate followed by four zero columns gives
-- a spherical model through the third stable stem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base using (AbGroup)

private module ColumnCover where
  -- After identifying the bottom Postnikov stage, lift its generator
  -- and use a cohomology gap to obtain the next connectivity degree.

  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Equiv using (fiber)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  import Cubical.HITs.Truncation as Tr
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
  open import Cubical.ZCohomology.Base using (coHomK-ptd)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited; sphere)
  open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
  open import HopfKernel.AttachmentKernel using (post-injective)
  open import CellObstruction using (Null)
  import RelativeGapCover
  import TripleCriterion
  open IsGroupHom using (pres1)

  module At (n : ℕ) (C : Pointed₀) (c : isConnected (5 + n) (typ C))
    (gap : (B : AbGroup ℓ-zero) (f : typ C → EM B (5 + n)) → Null f) where
    d = 4 + n
    X = S₊∙ d
    K = coHomK-ptd d
    Cover = T.∥ Σ[ g ∈ (X →∙ C) ] isConnectedFun (6 + n) (fst g) ∥₁
    module By (q : C →∙ K) (cq : isConnectedFun (6 + n) (fst q)) where
      private
        module Chosen (g : X →∙ C) (h : (x : typ X) → fst q (fst g x) ≡ Tr.∣ x ∣ₕ) where
          module L = π'LES g
          abstract
            composite : isConnectedFun (6 + n) (fst (q ∘∙ g))
            composite = subst (isConnectedFun (6 + n)) (sym (funExt h))
              (truncation-unit-connected (6 + n))

            start : isConnectedFun (5 + n) (fst g)
            start = isConnectedFunCancel' (fst g) (fst q) (5 + n) cq
              (isConnectedFunSubtr (5 + n) 1 _ composite)

            mono : isInjective (π'∘∙Hom (3 + n) g)
            mono x k = post-injective (3 + n) (q ∘∙ g)
              (subst (λ l → isConnectedFun l (fst (q ∘∙ g))) (+-comm 2 d) composite) x
              (square x ∙ cong (fst (π'∘∙Hom (3 + n) q)) k ∙ pres1 (snd (π'∘∙Hom (3 + n) q)))
              where
              square : (y : π' d X) → fst (π'∘∙Hom (3 + n) (q ∘∙ g)) y
                ≡ fst (π'∘∙Hom (3 + n) q) (fst (π'∘∙Hom (3 + n) g) y)
              square = S.elim (λ _ → S.isSetPathImplicit) λ u → cong S.∣_∣₂ (∘∙-assoc q g u)

            vanishes : isContr (π' d L.fib)
            vanishes = 1π' d , λ x → T.rec (S.squash₂ _ _) (λ { (v , t) →
              sym (L.Im-A→B⊂Ker-B→fib (3 + n) v (onto v)) ∙ t })
              (L.Ker-fib→A⊂Im-B→fib (3 + n) x
                (mono _ (L.Im-fib→A⊂Ker-A→B (3 + n) _ T.∣ x , refl ∣₁)))
              where
              onto : isSurjective (π'∘∙Hom d g)
              onto = RelativeGapCover.At.onto n (isConnectedSubtr' n 5 (sphereConnected d)) g start gap

            finish : isConnectedFun (6 + n) (fst g)
            finish y = T.rec isPropIsContr (λ p → subst (λ u → isConnected (6 + n) (fiber (fst g) u)) p
              (TripleCriterion.higher L.fib (3 + n) (start (pt C)) vanishes))
              (inhabited (isConnectedSubtr' (3 + n) 1 (isConnectedPath d c (pt C) y)))

      abstract
        found : Cover
        found = T.rec T.squash₁ (λ v → T.map
          (λ r → let g = fst ∘ v , r in g , Chosen.finish g (snd ∘ v))
          (inhabited (isConnectedSubtr' (3 + n) 1 (isConnectedPath d c (fst (v (pt X))) (pt C)))))
          (sphere d (λ x → fiber (fst q) Tr.∣ x ∣ₕ) λ x → isConnectedSubtr (5 + n) 1 (cq _))

private module ColumnSphere where
  -- The first surviving integral cohomology class determines a sphere
  -- in a highly connected quotient. Recognition uses its universal
  -- property for all coefficients, without a choice of cohomology basis
  -- on the quotient itself.

  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.HLevels hiding (extend)
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; invEquiv; retEq; equivToIso)
  open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv; isoToEquiv; isoFunInjective)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn using (S₊; S₊∙)
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.Truncation as Tr
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
  open import Cubical.ZCohomology.Properties using (isConnectedKn)
  open import CohomologyCoordinates using (Coordinates; realize)
  open import SyntheticGeometry.Cellular.EMRecognition using (connected-truncated-model)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; inhabited; sphere)
  open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)

  module At (n : ℕ) {A U : Type₀} (j : A → U)
      (dim : Dimension ℓ-zero (2 + n) A) (cj : isConnectedFun (4 + n) j)
      (t : U → coHomK (4 + n))
      (basis : (B : AbGroup ℓ-zero) → Coordinates (4 + n) t (EM∙ B (4 + n))) where
    d = 4 + n
    C = P.cofib∙ j
    K = coHomK-ptd d
    Y = Tr.hLevelTrunc∙ (6 + n) C
    C₀ = isConnectedCofib (3 + n) {f = j} cj

    private
      u : typ C → typ Y
      u = Tr.∣_∣ₕ
      tY : isOfHLevel (6 + n) (typ Y)
      tY = Tr.isOfHLevelTrunc (6 + n)
      cY : isConnected (5 + n) (typ Y)
      cY = isOfHLevelRespectEquiv 0 (isoToEquiv (Tr.truncOfTruncIso (5 + n) 1)) C₀
      cK = isConnectedKn (3 + n)
    Reading = T.∥ Σ[ q ∈ (C →∙ K) ] isConnectedFun (6 + n) (fst q) ∥₁

    module By (B G : AbGroup ℓ-zero) (ey : EM∙ B d ≃∙ Y) (ek : EM∙ G d ≃∙ K) where
      e = fst ey
      read : (G : AbGroup ℓ-zero) → (K →∙ EM∙ G d) ≃ S.∥ (U → EM G d) ∥₂
      read G = realize d t (EM∙ G d) , basis G
      f : K →∙ EM∙ B d
      f = invEq (read B) S.∣ invEq e ∘ u ∘ P.inr ∣₂
      p : typ K → typ Y
      p = fst e ∘ fst f

      abstract
        extends : T.∥ p ∘ t ≡ u ∘ P.inr ∥₁
        extends = T.map (λ a → cong (fst e ∘_) a ∙ funExt λ x → secEq e (u (P.inr x)))
          (Iso.fun S.PathIdTrunc₀Iso (secEq (read B) S.∣ invEq e ∘ u ∘ P.inr ∣₂))

        rigid : (g : typ K → typ K) → g ∘ t ≡ t → T.∥ ((x : typ K) → g x ≡ x) ∥₁
        rigid g a = T.map fix (inhabited (isConnectedSubtr' (3 + n) 1
          (isConnectedPath d (isConnectedEM {G' = G} d) _ _)))
          where
          r : EM G d ≃ typ K
          r = fst ek
          h : K →∙ EM∙ G d
          h = invEq r , cong (invEq r) (sym (snd ek)) ∙ retEq r _
          fix : fst h (g (pt K)) ≡ pt (EM∙ G d) → (x : typ K) → g x ≡ x
          fix b x = isoFunInjective (equivToIso (invEquiv r)) (g x) x
            (cong (λ w → fst w x) (isoFunInjective (equivToIso (read G)) (fst h ∘ g , b) h
              (cong S.∣_∣₂ (cong (fst h ∘_) a))))

      module Given (a : p ∘ t ≡ u ∘ P.inr) (z : (x : A) → pt K ≡ t (j x)) where
        private
          q : typ C → typ K
          q (P.inl _) = pt K
          q (P.inr x) = t x
          q (P.push x i) = z x i
          r : typ Y → typ K
          r = Tr.rec (Tr.isOfHLevelTrunc (6 + n)) q
          module Fill (y : p (pt K) ≡ u (pt C)) where
            Gap : A → Type₀
            Gap x = PathP (λ i → p (q (P.push x i)) ≡ u (P.push x i)) y (funExt⁻ a (j x))
            patch : T.∥ ((x : A) → Gap x) ∥₁
            patch = dim Gap (λ x → isConnectedPathP (3 + n)
              {A = λ i → p (q (P.push x i)) ≡ u (P.push x i)}
              (isConnectedPath d cY _ _) _ _)
            extend : ((x : A) → Gap x) → (x : typ C) → p (q x) ≡ u x
            extend b (P.inl _) = y
            extend b (P.inr x) = funExt⁻ a x
            extend b (P.push x i) = b x i

          abstract
            right : T.∥ ((x : typ Y) → p (r x) ≡ x) ∥₁
            right = T.rec T.squash₁ (λ y → T.map
              (λ b → Tr.elim (λ x → isOfHLevelPath (6 + n) tY (p (r x)) x)
                (Fill.extend y b)) (Fill.patch y)) (inhabited (isConnectedSubtr' (3 + n) 1
                (isConnectedPath d cY (p (pt K)) (u (pt C)))))

            left : T.∥ ((x : typ K) → r (p x) ≡ x) ∥₁
            left = rigid (r ∘ p) (cong (r ∘_) a)

            connected : isConnectedFun (6 + n) q
            connected = T.rec (isPropΠ λ _ → isPropIsContr) (λ l →
              T.rec (isPropΠ λ _ → isPropIsContr) (λ w → isConnectedComp r u (6 + n)
                (isEquiv→isConnected r (isoToIsEquiv (iso r p l w)) (6 + n))
                (truncation-unit-connected (6 + n))) right) left

        found : Reading
        found = T.∣ (q , refl) , connected ∣₁

      abstract
        reading : Reading
        reading = T.rec T.squash₁ (λ a → T.rec T.squash₁ (Given.found a)
          (dim (λ x → pt K ≡ t (j x)) λ x → isConnectedSubtr (3 + n) 1
            (isConnectedPath d cK _ _))) extends

    abstract
      column : Reading
      column = By.reading (fst m) (fst k) (snd m) (snd k)
        where
        m : Σ[ G ∈ AbGroup ℓ-zero ] (EM∙ G d ≃∙ Y)
        m = connected-truncated-model (2 + n) Y cY tY
        k : Σ[ G ∈ AbGroup ℓ-zero ] (EM∙ G d ≃∙ K)
        k = connected-truncated-model (2 + n) K cK (Tr.isOfHLevelTrunc (6 + n))

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Base using (coHomK)
open import CohomologyCoordinates using (Coordinates)
open import SyntheticGeometry.Cellular.HomotopyDimension using (Dimension; inhabited; sphere; weaken)
open import CellObstruction using (Null)
import RelativeMooreDetection

import CofibreGapMap

Gap : (n : ℕ) (X : Type₀) → Type₁
Gap n X = (B : AbGroup ℓ-zero) (g : X → EM B n) → Null g

module Quotient (n : ℕ) {A U : Type₀} (j : A → U)
    (dim : Dimension ℓ-zero n A) (gap : Gap (2 + n) U) where
  private
    module Patch (B : AbGroup ℓ-zero) (g : P.cofib j → EM B (2 + n)) (z : EM B (2 + n))
      (a : (g ∘ P.inr) ≡ (λ _ → z)) (b : g (P.inl tt) ≡ z) where
      Filling : A → Type₀
      Filling x = PathP (λ i → g (P.push x i) ≡ z) b (funExt⁻ a (j x))
      patch : T.∥ ((x : A) → Filling x) ∥₁
      patch = dim Filling λ x → isConnectedPathP (1 + n)
        {A = λ i → g (P.push x i) ≡ z}
        (isConnectedPath (2 + n) (isConnectedEM {G' = B} (2 + n)) _ _) _ _
      apply : ((x : A) → Filling x) → (y : P.cofib j) → g y ≡ z
      apply h (P.inl _) = b
      apply h (P.inr x) = funExt⁻ a x
      apply h (P.push x i) = h x i

  abstract
    lift-gap : Gap (2 + n) (P.cofib j)
    lift-gap B g = T.rec T.squash₁ (λ { (z , a) → T.rec T.squash₁ (λ b →
      T.map (λ h → z , funExt (Patch.apply B g z a b h)) (Patch.patch B g z a b))
        (inhabited (isConnectedSubtr' (1 + n) 1
          (isConnectedPath (2 + n) (isConnectedEM {G' = B} (2 + n)) (g (P.inl tt)) z))) })
      (gap B (g ∘ P.inr))

module At (n : ℕ) {A U : Type₀} (j : A → U)
    (dim : Dimension ℓ-zero (2 + n) A) (cj : isConnectedFun (4 + n) j)
    (t : U → coHomK (4 + n))
    (basis : (B : AbGroup ℓ-zero) → Coordinates (4 + n) t (EM∙ B (4 + n)))
    (e₁ : Gap (5 + n) U) (e₂ : Gap (6 + n) U)
    (e₃ : Gap (7 + n) U) (e₄ : Gap (8 + n) U) where
  module A₀ = ColumnSphere.At n j dim cj t basis using (C; C₀; column; d)
  open A₀ using (d; C; C₀)
  private
    e = weaken dim
    f = weaken e
    h = weaken f
    module B = ColumnCover.At n C C₀ (Quotient.lift-gap (3 + n) j e e₁) using (module By)
    X = S₊∙ d

    module On (g : X →∙ C) (c : isConnectedFun (6 + n) (fst g)) where
      a = isConnectedCofib (5 + n) {f = fst g} c
      b = RelativeMooreDetection.At.rise g d (sphere d) a (Quotient.lift-gap d j f e₂)
      r = RelativeMooreDetection.At.rise g (5 + n) (weaken (sphere d)) b
        (Quotient.lift-gap (5 + n) j h e₃)
      s = RelativeMooreDetection.At.rise g (6 + n) (weaken (weaken (sphere d))) r
        (Quotient.lift-gap (6 + n) j (weaken h) e₄)
      module D = CofibreGapMap.At 4 (5 + n) (isConnectedSubtr' n 5 (sphereConnected d)) g c
        using (improves)

      abstract
        finish : isConnectedFun (9 + n) (fst g)
        finish = D.improves s

  abstract
    cover : T.∥ Σ[ g ∈ (X →∙ C) ] isConnectedFun (9 + n) (fst g) ∥₁
    cover = T.rec T.squash₁ (λ { (q , c) → T.map
      (λ { (g , a) → g , On.finish g a }) (B.By.found q c) }) A₀.column
