{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST

private
  module JamesMixedEvaluation where
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure using (coHomGr; coHomFun; coHomMorph; _+ₕ_; -ₕ_; -ₖ_)
    open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; _⌣_)
    open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistᵣ)
    import Cubical.HITs.Pushout as P
    open import SixRimCalibration using (SameSign)
    import StemSeven.JamesReading as J₂
    import StemSeven.JamesFinite as J₃
    import StemSeven.JamesFiniteNull as Fin
    import StemSeven.JamesMixedBoundary as B
    import StemSeven.JamesCone as U
    import StemSeven.JamesCupFormula as Six
    import StemSeven.JamesProduct as Words
    import StemSeven.JamesMixedCup as M

    private
      three : {X : Type₀} → coHom 12 X → coHom 12 X
      three x = x +ₕ (x +ₕ x)
      wordQ = Words.quadratic ∘ Words.as-words
      cubic = Words.cubic ∘ Words.as-words
      at-frame = coHomFun 12 B.frame
      at-cap = coHomFun 12 B.collapse
      cutoff : typ J₂.stage → B.Cone
      cutoff = P.inr
      restrict₈ : (a b : B.Cone → coHomK 8) →
        ST.∣ (a ∘ cutoff) ∣₂ ≡ ST.∣ (b ∘ cutoff) ∣₂ → ST.∣ a ∣₂ ≡ ST.∣ b ∣₂
      restrict₈ a b p = Iso.inv ST.PathIdTrunc₀Iso
        (PT.map (λ q → B.agree₈ a b (funExt⁻ q)) (Iso.fun ST.PathIdTrunc₀Iso p))

    QuadraticCalibration = SameSign (coHomGr 8 (typ J₂.stage))
      ST.∣ wordQ ∘ fst Fin.include ∣₂ ST.∣ (λ x → Tr.∣ fst J₂.collapse x ∣ₕ) ∣₂

    module Evaluate (f : S₊∙ 11 →∙ J₂.Q.fib) (over : (s : S₊ 11) → fst (fst f s) ≡ B.α s)
      (h : M.Trivialization) (ext : M.Extension h) (d : U.Top → coHomK 12)
      (desc : (w : typ J₃.three) → d (U.embed w) ≡ cubic w) where
      private
        module V = B.ForLift f over
        module E = V.Evaluate h ext
        q-class = ST.∣ V.quadratic ∣₂
        l-class = ST.∣ B.linear ∣₂
        w-class = ST.∣ (wordQ ∘ B.frame) ∣₂

      disk-class = ST.∣ (d ∘ U.top-sphere) ∣₂
      functional-class = ST.∣ B.deloop E.evaluation ∣₂

      private
        disk-on-cone : at-cap (three disk-class) ≡ l-class ⌣ w-class
        disk-on-cone = cong three (cong ST.∣_∣₂ (funExt λ x →
           cong d (sym (funExt⁻ U.frame-collapse x)) ∙ desc (B.frame x)))
          ∙ sym (cong at-frame Six.stage-cup)

        mixed-on-cone : at-cap functional-class ≡ l-class ⌣ q-class
        mixed-on-cone = cong ST.∣_∣₂ (sym E.boundary-evaluation)

      -- The two sides are now H¹²-classes on the top *sphere*.
      triple-evaluation : QuadraticCalibration →
        SameSign (coHomGr 12 (S₊ 12)) (three disk-class) functional-class
      triple-evaluation (inl p) = inl (U.collapse-mono (three disk-class) functional-class
        (disk-on-cone ∙ cong (l-class ⌣_) (restrict₈ (wordQ ∘ B.frame) V.quadratic p) ∙ sym mixed-on-cone))
      triple-evaluation (inr p) = inr (U.collapse-mono (three disk-class) (-ₕ functional-class)
        (disk-on-cone ∙ cong (l-class ⌣_) (restrict₈ (wordQ ∘ B.frame) (λ x → -ₖ V.quadratic x) p)
          ∙ sym (-ₕDistᵣ 4 8 l-class q-class) ∙ cong -ₕ_ (sym mixed-on-cone)
          ∙ sym (IsGroupHom.presinv (snd (coHomMorph 12 B.collapse)) functional-class)))

private
  module JamesConeUnit where
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Int using (abs)
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.ZCohomology.Base using (coHomK)
    open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sⁿ≅ℤ)
    import StemSeven.JamesTopDisk as Disk
    import StemSeven.JamesDiskUnit as Cubic
    import StemSeven.JamesCone as Cone
    open import StemSeven.JamesBoundary using (module Stage)

    same-top : Disk.top ≡ Cone.top-sphere
    same-top i north = Disk.top north
    same-top i south = Disk.top south
    same-top i (merid s j) = Disk.disk-meridian s j

    cone-unit : (f : Cone.Top → coHomK 12) → ((w : Stage.𝕁 3) → f (Cone.embed w) ≡ Cubic.γ w)
      → abs (Iso.fun (fst (Hⁿ-Sⁿ≅ℤ 11)) ST.∣ f ∘ Cone.top-sphere ∣₂) ≡ 1
    cone-unit f h = cong (λ t → abs (Iso.fun (fst (Hⁿ-Sⁿ≅ℤ 11)) ST.∣ f ∘ t ∣₂)) (sym same-top)
      ∙ Cubic.disk-unit f h

private
  module JamesDegreeThree where
    open import Cubical.Data.Nat using (isSetℕ; zero; suc)
    open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; abs→⊎; -_; _+_)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.ZCohomology.GroupStructure using (_+ₕ_)
    open import SixRimCalibration using (SameSign; sign-map)
    import StemSeven.JamesReading as J
    import StemSeven.JamesMixedCup as M
    import StemSeven.JamesMixedDegree as D
    import StemSeven.JamesBottomCollapse as R
    import StemSeven.JamesMixedBoundary as B

    import StemSeven.JamesDiskUnit as Cubic

    import StemSeven.JamesCone as Q
    import StemSeven.JamesFinite as Fin
    open import Cubical.ZCohomology.Base using (coHomK)

    private
      magnitude : (x : ℤ) → abs (- x) ≡ abs x
      magnitude (pos zero) = refl
      magnitude (pos (suc n)) = refl
      magnitude (negsuc n) = refl

      equal-magnitudes : {x y : ℤ} → SameSign ℤGroup x y → abs y ≡ abs x
      equal-magnitudes (inl p) = cong abs (sym p)
      equal-magnitudes {y = y} (inr p) = sym (magnitude y) ∙ cong abs (sym p)

      triple-unit : (x : ℤ) → abs x ≡ 1 → abs (x + (x + x)) ≡ 3
      triple-unit x p with abs→⊎ x 1 p
      ... | inl q = cong (λ z → abs (z + (z + z))) q
      ... | inr q = cong (λ z → abs (z + (z + z))) q

    -- The orientation of either sphere is immaterial to this degree.
    calibrated-degree-three : JamesMixedEvaluation.QuadraticCalibration → (f : S₊∙ 11 →∙ J.Q.fib)
      (over : (s : S₊ 11) → fst (fst f s) ≡ B.α s)
      (h : M.Trivialization) (ext : M.Extension h) →
      abs (fst (D.pairing (fst ext)) (fst (R.L.A→B 10) ST.∣ f ∣₂)) ≡ 3
    calibrated-degree-three calibrated f over h ext = PT.rec (isSetℕ _ _) choose Cubic.descended-cubic
      where
      choose : (Σ[ d ∈ (Q.Top → coHomK 12) ] ((w : typ Fin.three) → d (Q.embed w) ≡ Cubic.γ w)) →
        abs (fst (D.pairing (fst ext)) (fst (R.L.A→B 10) ST.∣ f ∣₂)) ≡ 3
      choose (d , desc) = cong abs (D.evaluates (fst ext) f) ∙ equal-magnitudes
        (sign-map D.H¹²-degree (E.triple-evaluation calibrated))
        ∙ cong abs split ∙ triple-unit _ (JamesConeUnit.cone-unit d desc)
        where
        module E = JamesMixedEvaluation.Evaluate f over h ext d desc
        a = E.disk-class
        value = fst D.H¹²-degree
        split : value (a +ₕ (a +ₕ a)) ≡ value a + (value a + value a)
        split = IsGroupHom.pres· (snd D.H¹²-degree) a (a +ₕ a)
          ∙ cong (value a +_) (IsGroupHom.pres· (snd D.H¹²-degree) a a)

open import Cubical.Data.Int using (abs)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import StemSeven.JamesReading as J
import StemSeven.JamesMixedCup as M
import StemSeven.JamesMixedDegree as D
import StemSeven.JamesBottomCollapse as R
import StemSeven.JamesMixedBoundary as B
import StemSeven.JamesQuadratic as Quadratic

-- The absolute degree is independent of the chosen relative lift and cup extension.
attaching-degree-three : (f : S₊∙ 11 →∙ J.Q.fib)
  (over : (s : S₊ 11) → fst (fst f s) ≡ B.α s)
  (h : M.Trivialization) (ext : M.Extension h) →
  abs (fst (D.pairing (fst ext)) (fst (R.L.A→B 10) ST.∣ f ∣₂)) ≡ 3
attaching-degree-three = JamesDegreeThree.calibrated-degree-three Quadratic.collapse-calibration
