{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunCoefficients where

open import Cubical.Foundations.Prelude
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T

private
  module RimRunOrient where
    -- Reverse the domain orientation in the negative degree case.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
    open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
    open import Cubical.Data.Int using (ℤ; pos; negsuc; abs→⊎)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·-negsuc)
    open import StemSeven.MiddleOrder using (Degree)

    X = S₊∙ 3
    twice : X →∙ X
    twice = ∙Π (idfun∙ X) (idfun∙ X)
    private
      G = π'Gr 2 X
      module U = GroupStr (snd G)
      v : fst G
      v = ST.∣ idfun∙ X ∣₂
      r = -Π (idfun∙ X)
      h = π'∘∙Hom 2 twice
      s = π'∘∙Hom 2 r
      abstract
        inv : ST.∣ r ∘∙ r ∣₂ ≡ v
        inv = IsGroupHom.presinv (snd s) v ∙ cong U.inv (cong ST.∣_∣₂ (∘∙-idˡ r))
          ∙ GroupTheory.invInv G v

        yes : pos 2 ℤ[ G ]· v ≡ ST.∣ twice ∣₂
        yes = cong (v U.·_) (U.·IdR v)

        no : negsuc 1 ℤ[ G ]· v ≡ ST.∣ twice ∘∙ r ∣₂
        no = ℤ·-negsuc G 1 v ∙ cong U.inv (yes ∙ sym (cong ST.∣_∣₂ (∘∙-idˡ twice)))
          ∙ sym (IsGroupHom.presinv (snd h) v)

        swap : T.∥ P.cofib (fst (twice ∘∙ r)) ≃ P.cofib (fst twice) ∥₁
        swap = T.map (λ p →
          let q = funExt⁻ (cong fst p)
              e = isoToEquiv (iso (fst r) (fst r) q q)
          in P.pushoutEquiv' (λ _ → tt) (fst (twice ∘∙ r)) (λ _ → tt) (fst twice) e (idEquiv _) (idEquiv _) refl refl)
          (Iso.fun (ST.PathIdTrunc₀Iso {a = r ∘∙ r} {b = idfun∙ X}) inv)

    abstract
      orient : (a : X →∙ X) → Degree 2 a 2 → T.∥ P.cofib (fst a) ≃ P.cofib (fst twice) ∥₁
      orient a (d , p , eq) with abs→⊎ d 2 p
      ... | inl t = T.map (λ q → P.pushoutEquiv' (λ _ → tt) (fst a) (λ _ → tt) (fst twice)
          (idEquiv _) (idEquiv _) (idEquiv _) refl (cong fst q))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = a} {b = twice})
          (eq ∙ cong (_ℤ[ G ]· v) t ∙ yes))
      ... | inr t = T.rec T.squash₁ (λ q → subst (λ f → T.∥ P.cofib (fst f) ≃ P.cofib (fst twice) ∥₁)
          (sym q) swap)
        (Iso.fun (ST.PathIdTrunc₀Iso {a = a} {b = twice ∘∙ r})
          (eq ∙ cong (_ℤ[ G ]· v) t ∙ no))

private
  module RimRunBockstein where
    -- The degree-two Moore cone has a nonzero first square. Every
    -- fourth class is pulled back from S⁴, giving at most two classes.
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.Univalence using (ua)
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Data.Empty as Empty using (isProp⊥)
    open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; coHomRed; 0ₕ; 0ₕ∙)
    open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sⁿ,G]≅G)
    import SyntheticGeometry.Cellular.HomotopyDimension as D
    open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH; SqH-zero)
    open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (SqRed)
    open import HopfInvariantOne.Geometry.DegreeTwoSquareDetection using (first-stage-degree-two)
    open import StemSeven.JamesDescent using (module Tiny)
    open import StemSeven.RimRunMod using (H; via)
    open import StemSeven.PairCollapse using (collapse)
    open RimRunOrient using (twice; orient)
    open import StemSeven.MiddleOrder using (Degree)

    Onto : (A : Type₀) → Type₀
    Onto A = (x : H 4 A) → T.∥ Σ[ a ∈ H 3 A ] SqH 3 1 (2 , refl) a ≡ x ∥₁

    private
      M = P.cofib (fst twice)
      U = P.cofib∙ (fst twice)
      w = fst (Hⁿ[Sⁿ,G]≅G ℤ/2 3)
      p : M → S₊ 4
      p = collapse
      pull : H 4 (S₊ 4) → H 4 M
      pull = coHomFun 4 p

      abstract
        forget : (x : coHomRed 4 ℤ/2 U) → ST.map fst x ≡ 0ₕ 4 → x ≡ 0ₕ∙ 4
        forget = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ f q →
          Iso.inv ST.PathIdTrunc₀Iso (T.map (constantPointed≡ f)
            (Iso.fun (ST.PathIdTrunc₀Iso {a = fst f}) q))

        compare : (x : coHomRed 3 ℤ/2 U) →
          ST.map fst (SqRed 3 1 (2 , refl) x) ≡ SqH 3 1 (2 , refl) (ST.map fst x)
        compare = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

        small : (x y : H 4 M) → ¬ (y ≡ 0ₕ 4) → T.∥ (x ≡ y) ⊎ (x ≡ 0ₕ 4) ∥₁
        small x y nz = T.map2 (λ { (u , a) (v , b) → cases u v a b
          (Tiny.repeated (fst w u) (fst w v) (fst w (0ₕ 4))) })
          (via 3 (fst twice) (D.sphere 3) x) (via 3 (fst twice) (D.sphere 3) y)
          where
          inj : (u v : H 4 (S₊ 4)) → fst w u ≡ fst w v → pull u ≡ pull v
          inj u v q = cong pull (sym (retEq w u) ∙ cong (invEq w) q ∙ retEq w v)
          cases : (u v : H 4 (S₊ 4)) → x ≡ pull u → y ≡ pull v →
            (fst w u ≡ fst w v) ⊎ ((fst w v ≡ fst w (0ₕ 4)) ⊎ (fst w u ≡ fst w (0ₕ 4))) →
            (x ≡ y) ⊎ (x ≡ 0ₕ 4)
          cases u v a b (inl r) = inl (a ∙ inj u v r ∙ sym b)
          cases u v a b (inr (inl r)) = Empty.rec (nz (b ∙ inj v (0ₕ 4) r))
          cases u v a b (inr (inr r)) = inr (a ∙ inj u (0ₕ 4) r)

        standard : Onto M
        standard x = T.rec T.squash₁ (λ { (a , nz) →
          let u : H 3 M
              u = ST.map fst a
          in T.map (λ { (inl q) → u , sym q
                      ; (inr q) → 0ₕ 3 , SqH-zero 3 1 (2 , refl) ∙ sym q })
            (small x (SqH 3 1 (2 , refl) u) (λ q → nz (forget _ (compare a ∙ q)))) })
          (first-stage-degree-two 1)

    abstract
      square : (a : S₊∙ 3 →∙ S₊∙ 3) → Degree 2 a 2 → Onto (P.cofib (fst a))
      square a d = T.rec (isPropΠ λ _ → T.squash₁) (λ e → subst Onto (sym (ua e)) standard)
        (orient a d)

private
  module RimRunOdd where
    -- The suspension of a degree ±3 map acts as identity on H⁶(S⁶; F₂).
    -- Pulling back along the neighboring collapse therefore gives zero.
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (isoFunInjective)
    open import Cubical.Foundations.Equiv using (equivToIso)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; abs→⊎)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    open import Cubical.HITs.Susp using (Susp; suspFun; north; south; merid; suspFunComp)
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
    open import Cubical.Algebra.Group.MorphismProperties
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun; 0ₕ)
    import SyntheticGeometry.Cellular.HomotopyDimension as D
    import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Coeff
    open import StemSeven.RimRunMod using (H; via)
    open import StemSeven.PairCollapse using (inc; collapse)
    open import StemSeven.EtaPre using (module With)
    open import StemSeven.MiddleOrder using (Degree)

    private
      K = EM∙ ℤ/2 6
      G = π'Gr 5 K
      e = compGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr 5 K))
        (Coeff.Coefficients.EM-homotopy-equivalence ℤ/2 4)
      A = ℤGroup/ 2
      E = suspMapπ'Hom {A = S₊∙ 5} 4
      abstract
        odd : (d : ℤ) → abs d ≡ 3 → (x : fst A) → d ℤ[ A ]· x ≡ x
        odd d p with abs→⊎ d 3 p
        ... | inl q = subst (λ j → (x : fst A) → j ℤ[ A ]· x ≡ x) (sym q)
          (ℤ/2-elim refl refl)
        ... | inr q = subst (λ j → (x : fst A) → j ℤ[ A ]· x ≡ x) (sym q)
          (ℤ/2-elim refl refl)

        fixed : (d : ℤ) → abs d ≡ 3 → (x : fst G) → d ℤ[ G ]· x ≡ x
        fixed d p x = isoFunInjective (equivToIso (fst e)) _ _
          (homPresℤ· (GroupEquiv→GroupHom e) x d ∙ odd d p _)

        action : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree 4 f 3 →
          (g : S₊∙ 6 →∙ K) → ST.∣ fst g ∘ suspFun (fst f) ∣₂ ≡ ST.∣ fst g ∣₂
        action f (d , p , q) g =
          let m = compGroupHom E (π'∘∙Hom 5 g)
              u = idfun∙ (S₊∙ 5)
          in cong ST.∣_∣₂ (cong (λ a → fst g ∘ fst a) (With.to-normal f))
            ∙ cong (ST.map fst) (cong (fst m) q ∙ homPresℤ· m ST.∣ u ∣₂ d ∙ fixed d p _)
            ∙ cong ST.∣_∣₂ (cong (λ a → fst g ∘ fst a) (sym (With.to-normal u))
              ∙ funExt λ { north → refl ; south → refl ; (merid x i) → refl })

        point : (x : typ K) → T.∥ x ≡ pt K ∥₁
        point x = D.inhabited (isConnectedPath 1 (isConnectedSubtr 2 5
          (isConnectedEM {G' = ℤ/2} 6)) x (pt K))

        scalar : (f : S₊∙ 5 →∙ S₊∙ 5) → Degree 4 f 3 → (z : H 6 (S₊ 6)) →
          coHomFun 6 (suspFun (fst f)) z ≡ z
        scalar f d = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          T.rec (ST.squash₂ _ _) (λ p → action f d (g , p)) (point (g (ptSn 6)))

        boundary : {X : Type₀} (a : S₊ 5 → X) → (x : P.cofib a) →
          suspFun a (collapse x) ≡ north
        boundary a (P.inl _) = refl
        boundary a (P.inr x) j = merid x (~ j)
        boundary a (P.push x i) j = merid (a x) (i ∧ ~ j)

    module On {X : Type₀} (a : S₊ 5 → X) (b : X → S₊ 5)
      (p : b (a (ptSn 5)) ≡ ptSn 5) (d : Degree 4 (b ∘ a , p) 3) where
      private
        r : P.cofib a → S₊ 6
        r = collapse
        w = suspFun (b ∘ a)
        abstract
          silent : (x : P.cofib a) → w (r x) ≡ north
          silent x = funExt⁻ (suspFunComp b a) (r x) ∙ cong (suspFun b) (boundary a x)

          kill : (z : H 6 (S₊ 6)) → coHomFun 6 r (coHomFun 6 w z) ≡ 0ₕ 6
          kill = ST.elim (λ _ → ST.isSetPathImplicit) λ g → T.rec (ST.squash₂ _ _)
            (λ h → cong ST.∣_∣₂ (funExt λ x → cong g (silent x) ∙ h)) (point (g north))

      abstract
        zero : D.Dimension ℓ-zero 5 X → (x : H 6 (P.cofib a)) → x ≡ 0ₕ 6
        zero dim x = T.rec (ST.squash₂ _ _) (λ { (z , h) →
          h ∙ cong (coHomFun 6 r) (sym (scalar (b ∘ a , p) d z)) ∙ kill z }) (via 5 a dim x)

-- Adjoining an arbitrary eight-cell leaves both coefficient tests
-- unchanged. The two signs of each degree have already been handled.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ)
open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH; SqH-natural)
import SyntheticGeometry.Cellular.HomotopyDimension as D
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.PairCollapse using (inc; collapse)
open import StemSeven.RimRunMod using (conn; attach; faithful; onto)
import StemSeven.InitialDegree as Two
import StemSeven.MiddleDegree as Three

module On (e : Enhanced) (y : S₊ 7 → P.cofib (Enhanced.a₆ e)) where
  open Enhanced e
  C = P.cofib y
  private
    X₄ = P.cofib a₃
    X₅ = P.cofib a₄
    X₆ = P.cofib a₅
    i₆ = inc y ∘ inc a₆
    i₄ = i₆ ∘ inc a₅ ∘ inc a₄
    module M = Three.On t r₆ e₆ r₈ e₈

    abstract
      d₅ : D.Dimension ℓ-zero 5 X₅
      d₅ = attach 4 a₄ (attach 3 a₃ (D.sphere 3))

      c₆ : isConnectedFun 7 i₆
      c₆ = isConnectedComp (inc y) (inc a₆) 7 (isConnectedFunSubtr 7 1 _ (conn 7 y)) (conn 6 a₆)

      c₄ : isConnectedFun 5 i₄
      c₄ = isConnectedComp i₆ (inc a₅ ∘ inc a₄) 5 (isConnectedFunSubtr 5 2 _ c₆)
        (isConnectedComp (inc a₅) (inc a₄) 5 (isConnectedFunSubtr 5 1 _ (conn 5 a₅)) (conn 4 a₄))

      vanish : (x : coHom 6 ℤ/2 X₆) → x ≡ 0ₕ 6
      vanish x = T.rec (ST.squash₂ _ _) (λ { (p , d) → RimRunOdd.On.zero a₅ collapse p d d₅ x }) M.degree₃

      first : RimRunBockstein.Onto X₄
      first x = T.rec T.squash₁ (λ { (p , d) → RimRunBockstein.square (a₃ , p) d x }) (Two.On.pointed e)

  abstract
    gap : (x : coHom 6 ℤ/2 C) → x ≡ 0ₕ 6
    gap x = faithful 6 i₆ c₆ x (0ₕ 6) (vanish (coHomFun 6 i₆ x))

    square : (x : coHom 4 ℤ/2 C) → T.∥ Σ[ a ∈ coHom 3 ℤ/2 C ] SqH 3 1 (2 , refl) a ≡ x ∥₁
    square x = T.map (λ { (b , p) →
      let a , q = onto 3 i₄ c₄ b
      in a , faithful 4 i₄ c₄ (SqH 3 1 (2 , refl) a) x
        (SqH-natural i₄ 3 1 (2 , refl) a ∙ cong (SqH 3 1 (2 , refl)) q ∙ p) })
      (first (coHomFun 4 i₄ x))
