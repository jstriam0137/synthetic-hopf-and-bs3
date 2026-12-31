{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeWideKernel where

-- The low equations suffice. In particular we do not kill Sq¹⁰ Sq¹v.
-- The extra equation would make it impossible to see Sq² Sq⁹v.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbeMiddleVanishing where
  -- If Sq¹z comes from the equation space, it is zero on both
  -- axes. Sq²z need not vanish there, but three coefficients suffice.

  open import Cubical.Data.Bool using (Bool; true; false)

  private module ProbeMiddlePivots where
    -- The two degree-61 pivots vanish on the image of Sq¹.
    -- In degree 62 we only need the three coefficients below.
    open import Cubical.Data.Nat using (zero)
    open IsGroupHom

    open import SteenrodCoefficient using (module Window; module B)
    import BinarySubspace as Sub
    import ProbeDecoder
    import SingleEMBasis

    open import TowerProbeEquations using (target; module I; module C; module From)
    open import ProbeMiddleSpan using (s₄₂; s₆; span61; span62)
    open import TowerProbe using (G)
    open import BinarySubspace using (Subspace; has; add; prop; base)
    import ProbeMiddleReadings as M
    import ProbeSecondKernel as V
    import ProbeThirdKernel as R

    private
      module A = SingleEMBasis.Window
      kill : (u : AbGroupHom (H target 62) Scalars) → Subspace (H target 62)
      has (kill u) x = fst u x ≡ false
      prop (kill u) x = B.is-set _ _
      base (kill u) = pres1 (snd u)
      add (kill u) x y a b = pres· (snd u) x y ∙ cong₂ B._+_ a b

    module Along (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
      module W = M.Along c e using (module R61; module R62; module V61; module V62)
      module D = ProbeDecoder.At (H target 61) (At.red-two target 61)
      module J42 = W.R61 (A.extend 47 13 (34 , refl)) R.w using (on₄₂; on₆; row)
      module J6 = W.V61 (A.extend 50 10 (40 , refl)) V.w using (on₄₂; on₆; row)
      module X = W.R62 (A.extend 47 14 (33 , refl)) R.Certified.wQ10x3x1 using (on₅₂; on₇; row)
      module Y = W.R62 (A.extend 47 14 (33 , refl)) R.Certified.wQ13x1 using (on₅₂; on₇; row)
      module Z = W.V62 (A.extend 50 11 (39 , refl)) V.Certified.wQ8x3 using (on₅₂; on₇; row)
      b0 b1 : D.Entry
      b0 = s₄₂ , J42.row
      b1 = s₆ , J6.row
      l1 = b1 ∷ []
      l0 = b0 ∷ l1

      abstract
        detects : (x : fst (H target 61)) → fst J42.row x ≡ false → fst J6.row x ≡ false → x ≡ 0ₕ∙ 61
        detects x a b = sym (span61 (D.correct l0) p q x)
          ∙ D.skip {s = l1} {x = x} {e = b0} a (D.skip {s = []} {x = x} {e = b1} b refl)
          where
          p : has (D.correct l0) s₄₂
          p = D.hit {s = l1} {x = s₄₂} {c = snd b0} J42.on₄₂
            (D.skip {s = []} {x = s₄₂} {e = b1} J6.on₄₂ refl)
          q : has (D.correct l0) s₆
          q = D.skip {s = l1} {x = s₆} {e = b0} J42.on₆ (D.hit {s = []} {x = s₆} {c = snd b1} J6.on₆ refl)

        first : (x : fst (H target 62)) → fst X.row x ≡ false
        first = span62 (kill X.row) X.on₅₂ X.on₇

        second : (x : fst (H target 62)) → fst Y.row x ≡ false
        second = span62 (kill Y.row) Y.on₅₂ Y.on₇

        third : (x : fst (H target 62)) → fst Z.row x ≡ false
        third = span62 (kill Z.row) Z.on₅₂ Z.on₇

  private module ProbeSecondRestriction where
    -- Restriction to V′ is injective in degree 61. The degree-62
    -- relation has zero coefficient at the word (8,3).
    open import Cubical.Data.Nat using (ℕ)
    import Cubical.HITs.SetTruncation as ST
    open IsGroupHom

    open import SteenrodCoefficient using (module Window; module B)
    import SingleEMBasis

    open import TowerProbeFibres using (module I; V′; j; q; target; f)
    open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
    open import ProbeSecondKernel using (module Certified)
    import TowerProbeRange
    open Certified using (module Q8x3)

    private
      module Q = I.Product (K 62) using (j; low; p)
      module J = Window 61 0 using (on-point; u; zero-on)
      module L = TowerProbeRange.S.Range 61 (40 , refl) using (mono)
      module M = TowerProbeRange.S.Range 62 (39 , refl) using (from-target)
      module F = Functor ℤ/2 62
      pull : {X Y : Pointed₀} (d : ℕ) → X →∙ Y → AbGroupHom (H Y d) (H X d)
      pull = coHomHom∙ {G = ℤ/2}

      read = compGroupHom (pull 62 f) Q8x3.χ
      row = compGroupHom (pull 62 Q.p) read

      abstract
        value : fst row J.u ≡ false
        value = cong (fst Q8x3.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62) refl))
          ∙ Q8x3.reads 10 (10 ∷ 1 ∷ []) (SqRed⁺ 52 10 (SqRed⁺ 51 1 Certified.A.u))
            (Certified.A.A.R.word-agrees 51 (10 ∷ 1 ∷ []) Certified.A.u) tt

        zero : (x : fst (H (K 62) 62)) → fst row x ≡ false
        zero = J.zero-on (SingleEMBasis.Window.generate 61 0 (61 , refl)) row
          (cong (fst row) (sym (J.on-point [] refl) ∙ transportRefl J.u) ∙ value , tt)

        section : (x : fst (H target 62)) →
          coHomFun∙ 62 Q.p (coHomFun∙ 62 Q.j x) ≡ x
        section x = isInjective→isMono (pull 62 Q.j) (Q.low 62 (0 , refl))
          {x = coHomFun∙ 62 Q.p (coHomFun∙ 62 Q.j x)} {y = x} (along (coHomFun∙ 62 Q.j x))
          where
          along : (z : fst (H (K 62) 62)) → coHomFun∙ 62 Q.j (coHomFun∙ 62 Q.p z) ≡ z
          along = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
            cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62) refl)

        killed : (x : fst (H target 62)) → fst read x ≡ false
        killed x = cong (fst read) (sym (section x)) ∙ zero (coHomFun∙ 62 Q.j x)

        low : (x : fst (H target 61)) → x ≡ 0ₕ∙ 61
        low x = Q.low 61 (1 , refl) x
          (isContr→isProp (SingleEMBasis.below (K 62) 61 (isConnectedEM 62)) _ _)

    abstract
      mono : isInjective (pull 61 j)
      mono = L.mono (λ x y → low x ∙ sym (low y))

      agree : (x y : fst (H (K 51) 62)) → coHomFun∙ 62 j x ≡ coHomFun∙ 62 j y →
        fst Q8x3.χ x ≡ fst Q8x3.χ y
      agree x y e = T.rec (B.is-set _ _) (λ { (v , t) → cancel
        (sym (pres· (snd Q8x3.χ) x y) ∙ cong (fst Q8x3.χ) (sym t) ∙ killed v) })
        (M.from-target _ (pres· (snd (pull 62 j)) x y
          ∙ cong₂ (AbGroupStr._+_ (snd (H V′ 62))) e refl ∙ At.red-two V′ 62 _))
        where
        cancel : {a b : Bool} → a B.+ b ≡ false → a ≡ b
        cancel {false} {b} p = sym p
        cancel {true} {false} p = p
        cancel {true} {true} p = refl

  open import Cubical.Data.Nat using (zero)
  open IsGroupHom

  open import SteenrodCoefficient using (module Window; module B)

  open import TowerProbeEquations using (target; module I; module C; module From)
  open import TowerProbe using (G; iv; ir)
  open import TowerProbeFibres using (j; U₀; p)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)

  import ProbeSecondKernel as V₀
  import ProbeThirdKernel as R₀

  module R = R₀.Certified

  module Over (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    module A = ProbeMiddlePivots.Along c e
    open From c using (equations)
    r : K 48 →∙ target
    r = equations ∘∙ ir
    v : K 51 →∙ target
    v = equations ∘∙ iv

    abstract
      detects : (x : fst (H target 61)) → coHomFun∙ 61 r x ≡ 0ₕ∙ 61 →
        coHomFun∙ 61 j (coHomFun∙ 61 v x) ≡ 0ₕ∙ 61 → x ≡ 0ₕ∙ 61
      detects x a b = A.detects x (cong (fst R.Pivot.χ) a ∙ pres1 (snd R.Pivot.χ))
        (cong (fst V₀.Certified.Pivot.χ) (ProbeSecondRestriction.mono _ b) ∙ pres1 (snd V₀.Certified.Pivot.χ))

    module Given (zr : fst (H (K 48) 60)) (zv : fst (H (K 51) 60))
      (x : fst (H target 61)) (y : fst (H target 62))
      (p₁ : coHomFun∙ 61 r x ≡ SqRed⁺ 60 1 zr)
      (q₁ : coHomFun∙ 61 j (coHomFun∙ 61 v x) ≡ coHomFun∙ 61 j (SqRed⁺ 60 1 zv))
      (p₂ : coHomFun∙ 62 r y ≡ SqRed⁺ 60 2 zr)
      (q₂ : coHomFun∙ 62 j (coHomFun∙ 62 v y) ≡ coHomFun∙ 62 j (SqRed⁺ 60 2 zv)) where
      private
        abstract
          same : coHomFun∙ 61 v x ≡ SqRed⁺ 60 1 zv
          same = isInjective→isMono (coHomHom∙ {G = ℤ/2} 61 j) ProbeSecondRestriction.mono
            {x = coHomFun∙ 61 v x} {y = SqRed⁺ 60 1 zv} q₁

          vanishes : x ≡ 0ₕ∙ 61
          vanishes = A.detects x
            (cong (fst R.Pivot.χ) p₁ ∙ R.annihilates zr)
            (cong (fst V₀.Certified.Pivot.χ) same ∙ V₀.Certified.annihilates zv)

      abstract
        third : zr ≡ R.D.scale R.value (fst R.rest zr)
        third = R.determine zr
          (sym p₁ ∙ cong (coHomFun∙ 61 r) vanishes ∙ pres1 (snd (coHomHom∙ 61 r)))
          (cong (fst R.Q10x3x1.χ) (sym p₂) ∙ A.first y)
          (cong (fst R.Q13x1.χ) (sym p₂) ∙ A.second y)

        second : zv ≡ V₀.Certified.D.scale V₀.Certified.value (fst V₀.Certified.rest zv)
        second = V₀.Certified.determine zv
          (sym same ∙ cong (coHomFun∙ 61 v) vanishes ∙ pres1 (snd (coHomHom∙ 61 v)))
          (ProbeSecondRestriction.agree (SqRed⁺ 60 2 zv) (coHomFun∙ 62 v y) (sym q₂) ∙ A.third y)

open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Nat using (ℕ; zero; _+_)
open IsGroupHom

open import SteenrodCoefficient using (module Window; module B)
import BinarySubspace as Sub

open import TowerProbeEquations using (target; module I; module C; module From)
open import TowerProbe using (G; iv; ir)
open import TowerProbeFibres using (j; V′)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
import ProbeSecondKernel as V₀
import ProbeThirdKernel as R₀
module V = V₀.Certified using (rest)
module R = R₀.Certified using (rest)

open import ProbeTargetCover using (connected)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import StableFiberPullback
private module Pivots = ProbeMiddleVanishing using (module Over)
import ProbePairWitness as Pair
open import ProbeComparisonRange using (source)
open import ProbeFibreProjection using (reads-eighth)
U₀ = G
p = idfun∙ G

iᵣ : K 48 →∙ U₀
iᵣ = ir
iᵥ : V′ →∙ U₀
iᵥ = iv ∘∙ j

module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
  f = From.equations c
  U = fiber∙ f
  p₀ : U →∙ G
  p₀ = fst , refl
  to-G = p ∘∙ p₀
  module A = Pivots.Over c e using (detects; r; v; module Given)
  module F (d : ℕ) = Functor ℤ/2 d
  module G₀ = AbGroupStr (snd (H U 60))
  pull : {X Y : Pointed₀} (d : ℕ) → X →∙ Y → AbGroupHom (H Y d) (H X d)
  pull = coHomHom∙ {G = ℤ/2}

  private
    abstract
      r : (d : ℕ) (x : fst (H target d)) →
        coHomFun∙ d A.r x ≡ coHomFun∙ d iᵣ (coHomFun∙ d f x)
      r d x = F.homotopy d A.r (f ∘∙ iᵣ) (λ _ → refl) x ∙ sym (F.compose d iᵣ f x)
      v : (d : ℕ) (x : fst (H target d)) →
        coHomFun∙ d j (coHomFun∙ d A.v x) ≡ coHomFun∙ d iᵥ (coHomFun∙ d f x)
      v d x = F.compose d j A.v x ∙ F.homotopy d (A.v ∘∙ j) (f ∘∙ iᵥ) (λ _ → refl) x
        ∙ sym (F.compose d iᵥ f x)

      mono : isInjective (pull 61 f)
      mono x q = A.detects x
        (r 61 x ∙ cong (coHomFun∙ 61 iᵣ) q ∙ pres1 (snd (pull 61 iᵣ)))
        (v 61 x ∙ cong (coHomFun∙ 61 iᵥ) q ∙ pres1 (snd (pull 61 iᵥ)))

  abstract
    onto : isSurjective (pull 60 to-G)
    onto x = T.map (λ { (v , t) → v , F.homotopy 60 to-G p₀ (λ _ → refl) v ∙ t })
      (StableFiberPullback.At.Range.onto 40 f source
        (isConnectedSubtr 43 13 connected) ℤ/2 60 (21 , refl) mono x)

    low : coHomFun∙ 55 to-G C.h ≡ 0ₕ∙ 55
    low = cong (coHomFun∙ 55 to-G) (sym e) ∙ cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55)
        (funExt λ y → cong (fst I.s) (cong fst (snd y)) ∙ snd I.s))

    high : coHomFun∙ 64 to-G C.eighth ≡ 0ₕ∙ 64
    high = cong (coHomFun∙ 64 to-G) (sym reads-eighth) ∙ cong ∣_∣₂
      (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 64)
        (funExt λ y i → fst (snd (snd y i))))

  ninth = coHomFun∙ 60 to-G Pair.a
  Result : fst (H U 60) → Type₀
  Result x = T.∥ Σ[ b ∈ Bool ] x ≡ (if b then ninth else 0ₕ∙ 60) ∥₁

  private
    module Given (z : fst (H G 60)) where
      y = coHomFun∙ 60 to-G z
      zv = coHomFun∙ 60 iv z
      zr = coHomFun∙ 60 ir z

      module AtSquare (k : ℕ) where
        d = 60 + k
        w = SqRed⁺ 60 k z
        m = coHomFun∙ d p w
        abstract
          vanishes : SqRed⁺ 60 k y ≡ 0ₕ∙ d → coHomFun∙ d p₀ m ≡ 0ₕ∙ d
          vanishes n = F.compose d p₀ p w ∙ SqRed⁺-natural 60 k to-G z ∙ n

          on-r : (x : fst (H target d)) → coHomFun∙ d f x ≡ m →
            coHomFun∙ d A.r x ≡ SqRed⁺ 60 k zr
          on-r x h = r d x ∙ cong (coHomFun∙ d iᵣ) h ∙ F.compose d iᵣ p w
            ∙ F.homotopy d (p ∘∙ iᵣ) ir (λ _ → refl) w ∙ SqRed⁺-natural 60 k ir z

          on-v : (x : fst (H target d)) → coHomFun∙ d f x ≡ m →
            coHomFun∙ d j (coHomFun∙ d A.v x) ≡ coHomFun∙ d j (SqRed⁺ 60 k zv)
          on-v x h = v d x ∙ cong (coHomFun∙ d iᵥ) h ∙ F.compose d iᵥ p w
            ∙ F.homotopy d (p ∘∙ iᵥ) (iv ∘∙ j) (λ _ → refl) w
            ∙ sym (F.compose d j iv w) ∙ cong (coHomFun∙ d j) (SqRed⁺-natural 60 k iv z)

      module First = AtSquare 1 using (m; on-r; on-v; vanishes)
      module Second = AtSquare 2 using (m; on-r; on-v; vanishes)

      abstract
        plain : (i k : Bool) → coHomFun∙ 60 to-G
          (Pair.G₁._+_ (if i then Pair.a else 0ₕ∙ 60) (if k then Pair.b else 0ₕ∙ 60)) ≡
          (if i then ninth else 0ₕ∙ 60)
        plain i k = pres· (snd (pull 60 to-G))
          (if i then Pair.a else 0ₕ∙ 60) (if k then Pair.b else 0ₕ∙ 60)
          ∙ cong₂ G₀._+_ (along i) (off k) ∙ G₀.+IdR _
          where
          along : (b : Bool) → coHomFun∙ 60 to-G (if b then Pair.a else 0ₕ∙ 60) ≡
            (if b then ninth else 0ₕ∙ 60)
          along true = refl
          along false = pres1 (snd (pull 60 to-G))
          off : (b : Bool) → coHomFun∙ 60 to-G (if b then Pair.b else 0ₕ∙ 60) ≡ 0ₕ∙ 60
          off true = SqRed⁺-natural 55 5 to-G C.h
            ∙ cong (SqRed⁺ 55 5) (low) ∙ pres1 (snd (SqRed⁺Hom {A = U} 55 5))
          off false = pres1 (snd (pull 60 to-G))

        finish : (x : fst (H target 61)) (s : fst (H target 62)) →
          coHomFun∙ 61 f x ≡ First.m → coHomFun∙ 62 f s ≡ Second.m → Result y
        finish x s h t = T.∣ i , cong (coHomFun∙ 60 to-G) (Pair.combine z i k J.second J.third)
          ∙ plain i k ∣₁
          where
          i k : Bool
          i = fst V.rest zv
          k = fst R.rest zr
          module J = A.Given zr zv x s (First.on-r x h) (First.on-v x h)
            (Second.on-r s t) (Second.on-v s t) using (second; third)

        reduce : SqRed⁺ 60 1 y ≡ 0ₕ∙ 61 → SqRed⁺ 60 2 y ≡ 0ₕ∙ 62 → Result y
        reduce q u = T.rec T.squash₁ (λ { (x , h) →
          T.rec T.squash₁ (λ { (s , t) → finish x s h t })
            (StableFiberPullback.At.Range.from-target 40 f source
              (isConnectedSubtr 43 13 connected) ℤ/2 62 (19 , refl) Second.m (Second.vanishes u)) })
            (StableFiberPullback.At.Range.from-target 40 f source
              (isConnectedSubtr 43 13 connected) ℤ/2 61 (20 , refl) First.m (First.vanishes q))

  abstract
    reduce : (x : fst (H U 60)) → SqRed⁺ 60 1 x ≡ 0ₕ∙ 61 → SqRed⁺ 60 2 x ≡ 0ₕ∙ 62 → Result x
    reduce x t s = T.rec T.squash₁ (λ { (z , h) → subst Result h
      (Given.reduce z (cong (SqRed⁺ 60 1) h ∙ t) (cong (SqRed⁺ 60 2) h ∙ s)) }) (onto x)
