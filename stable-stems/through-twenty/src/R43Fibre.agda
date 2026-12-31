{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43Fibre where

-- The primary and joint antecedents are realized together. On this
-- pair the last equation is the pullback of a single map on the base.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import FibreBoundaryNaturality
import EMTrackClass
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)

private module FibreSquareBoundary where
  -- Each coordinate of the loop arising from a square with two
  -- nullhomotopies transgresses to the corresponding coordinate of
  -- its first edge. The formula works before picking pointed lifts.

  open import Cubical.Data.Nat using (ℕ; suc)

  private module FibreTrackBoundary where
    -- A comparison path on the base, closed by the tautological
    -- path on a fibre, is a concrete antecedent for transgression.
    -- The endpoints of the comparison may vary over the base.
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Pushout.Base using (inl; inr; push)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using
      (isHomogeneousEM; EM→ΩEM+1; ΩEM+1→EM→ΩEM+1-gen; EM→ΩEM+1-gen-0ₖ)
    open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop; cup-suspend)
    open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-loop-standard; cup-suspension-standard)
    open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.HITs.SetTruncation using (squash₂)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath; isConnected)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import Cubical.Data.Nat using (+-comm)
    open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)

    module At (k : ℕ) where
      module D = EMTrackClass.At ℤ/2 k using (A; B; class; n; pointed; suffix; δ)
      open D using (δ; A; B; n)
      K = EM∙ ℤ/2
      abstract
        slide : {x a b y : B} (p : x ≡ a) (e : a ≡ b) (r : y ≡ b) (s : x ≡ y) (c : b ≡ 0ₖ (suc n)) →
          δ (p ∙∙ e ∙∙ sym r) s ≡ δ (p ∙ e ∙ c) (s ∙ r ∙ c)
        slide {x} {a} {b} {y} p e r s c =
          sym (D.suffix (p ∙∙ e ∙∙ sym r) s (r ∙ c))
          ∙ cong (λ l → δ l (s ∙ r ∙ c))
              (cong (_∙ (r ∙ c)) (doubleCompPath-elim p e (sym r))
              ∙ sym (assoc (p ∙ e) (sym r) (r ∙ c))
              ∙ cong ((p ∙ e) ∙_) (assoc (sym r) r c ∙ cong (_∙ c) (lCancel r) ∙ sym (lUnit c))
              ∙ sym (assoc p e c))

        close-square : {a x : B} (e : a ≡ 0ₖ (suc n)) (p : x ≡ a) (s : x ≡ 0ₖ (suc n)) (z : A) →
          z ≡ δ (p ∙ e) s →
          PathP (λ i → e i ≡ s i) (sym p) (cup-loop n z)
        close-square e p s z h = doubleCompPath-filler (sym e) (sym p) s ▷
          (doubleCompPath-elim (sym e) (sym p) s
            ∙ cong (_∙ s) (sym (symDistr p e))
            ∙ sym (ΩEM+1→EM→ΩEM+1-gen n _ (sym (p ∙ e) ∙ s))
            ∙ EM→ΩEM+1-gen-0ₖ n (δ (p ∙ e) s)
            ∙ cong (EM→ΩEM+1 n) (sym h)
            ∙ (λ i → fst (cup-loop-standard n (~ i)) z))

      module On {X Y : Pointed₀} (f : X →∙ Y) where
        module N = FibreBoundaryNaturality.Over f using (module C; module E; Boundary)
        open N using (module E; Boundary)
        F = fiber∙ f
        project = E.fiber-inclusion
        private
          c = connecting∙ (fst project)

        module For (t : Y →∙ K (suc n)) (s : (x : typ X) → fst t (fst f x) ≡ 0ₖ (suc n))
            (w : F →∙ K n)
            (eq : (v : typ F) → fst w v ≡ δ (cong (fst t) (snd v) ∙ snd t) (s (fst v))) where
          private
            abstract
              square : (v : typ E.layer) →
                fst t (fst E.evaluation v) ≡ fst (cup-suspend n w) (fst c v)
              square (inl tt) = snd t
              square (inr x) = s x
              square (push v i) j = close-square (snd t) (cong (fst t) (snd v)) (s (fst v)) (fst w v) (eq v) j i
          abstract
            transgresses : Boundary n ∣ w ∣₂ ∣ t ∣₂
            transgresses = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc n)) (funExt square))
              ∙ cong (coHomFun∙ (suc n) c) (cup-suspension-standard n ∣ w ∣₂)

        module With (t : typ Y → B) {b : B} (e : t (pt Y) ≡ b) (c₀ : b ≡ 0ₖ (suc n))
            (m : typ X → B) (r : (x : typ X) → m x ≡ b)
            (s : (x : typ X) → t (fst f x) ≡ m x) where
          value : typ F → A
          value (x , p) = δ (cong t p ∙∙ e ∙∙ sym (r x)) (s x)

          private
            t′ : Y →∙ K (suc n)
            t′ = t , e ∙ c₀
            end : (x : typ X) → t (fst f x) ≡ 0ₖ (suc n)
            end x = s x ∙ r x ∙ c₀
            abstract
              same : (v : typ F) → value v ≡ δ (cong t (snd v) ∙ snd t′) (end (fst v))
              same (x , p) = slide (cong t p) e (r x) (s x) c₀

              pointed : (v : value (pt F) ≡ 0ₖ n) → Boundary n (D.class F value) ∣ t′ ∣₂
              pointed v = For.transgresses t′ end (value , v) same
                ∙ sym (cong (fst (N.C.connecting n)) (D.pointed F (value , v)))

          abstract
            transgresses : Boundary n (D.class F value) (EMTrackClass.At.class ℤ/2 n Y t)
            transgresses = cong (coHomFun∙ (suc n) E.evaluation) (EMTrackClass.At.pointed ℤ/2 n Y t′)
              ∙ T.rec (squash₂ _ _) pointed
                (inhabited (isConnectedPath 1 (isConnectedSubtr 2 k
                  (subst (λ j → isConnected j A) (+-comm 2 k) (isConnectedEM {G' = ℤ/2} n)))
                  (value (pt F)) (0ₖ n)))

  open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong-∙∙)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)

  import EMFreeLoops

  module On {X Y : Pointed₀} (f : X →∙ Y) {P : Type} (a : typ Y → P)
      {b : P} (t : a (pt Y) ≡ b) (m : typ X → P)
      (r : (x : typ X) → m x ≡ b) (s : (x : typ X) → a (fst f x) ≡ m x) where
    module N = FibreBoundaryNaturality.Over f using (module C; Boundary)
    F = fiber∙ f

    route : (v : typ F) → a (fst f (fst v)) ≡ m (fst v)
    route (x , p) = cong a p ∙∙ t ∙∙ sym (r x)

    loop : (v : typ F) → m (fst v) ≡ m (fst v)
    loop (x , p) = sym (route (x , p)) ∙ s x

    module At (k : ℕ) (g : P → EMTrackClass.At.B ℤ/2 k)
        (e : g b ≡ 0ₖ (suc (suc k))) where
      module D = EMTrackClass.At ℤ/2 k using (A; class; n; δ)
      module L = EMFreeLoops.At ℤ/2 D.n using (val)
      module H = FibreTrackBoundary.At.On.With k f (λ y → g (a y))
        (cong g t) e (λ x → g (m x)) (λ x → cong g (r x)) (λ x → cong g (s x))
        using (transgresses; value)
      value : typ F → D.A
      value v = L.val (cong g (loop v))

      abstract
        same : (v : typ F) → H.value v ≡ value v
        same (x , p) =
          cong (λ z → D.δ z (cong g (s x))) (sym (cong-∙∙ g (cong a p) t (sym (r x))))
          ∙ cong L.val (sym (cong-∙ g (sym (route (x , p))) (s x)))

        transgresses : N.Boundary D.n (D.class F value)
          (EMTrackClass.At.class ℤ/2 D.n Y (λ y → g (a y)))
        transgresses = H.transgresses ∙ cong (fst (N.C.connecting D.n))
          (cong (D.class F) (funExt same))

open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import ProbeCalibratedBasis using (Y; top; R; q₃; q₅)
open import PointwiseAdem using (E)
open import TwentyRelativeDomain using (add)
open import AdamsTerms using (H)
import R43SecondarySquare as S

π : typ Y → S.Y
π t = fst t , fst (snd t)

module On {D : Pointed₀} (f : D →∙ Y) (z : typ D → S.Z)
    (q : (d : typ D) → z d ≡ pt S.I.Z)
    (h : (d : typ D) → S.a (π (fst f d)) ≡ S.b (z d)) where
  private module N = FibreBoundaryNaturality.Over f using (module E; Boundary)
  W = fiber∙ f
  module B = FibreSquareBoundary.On f (λ y → S.a (π y)) S.origin
    (λ d → S.b (z d)) (λ d → cong S.b (q d)) h using (module At)
  module B₁ = B.At 52 fst refl
  module B₂ = B.At 53 snd (snd S.I.s)
  module T (d : typ D) = S.At (π (fst f d)) (z d) (h d)

  defect : typ D → E 60
  defect d = T.obstruction d

  first : fst (H W 53)
  first = B₁.D.class W B₁.value
  second : fst (H W 54)
  second = B₂.D.class W B₂.value

  abstract
    reads₁ : N.Boundary 53 first top
    reads₁ = cong (coHomFun∙ 54 N.E.evaluation)
        (sym (EMTrackClass.At.pointed ℤ/2 53 Y (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ q₃))))
      ∙ B₁.transgresses

    reads₂ : N.Boundary 54 second R
    reads₂ = cong (coHomFun∙ 55 N.E.evaluation)
        (sym (EMTrackClass.At.pointed ℤ/2 54 Y (add 55 (Sq⁺∙ 51 4 ∘∙ q₃) (Sq⁺∙ 53 2 ∘∙ q₅))))
      ∙ B₂.transgresses

    formula : (w : typ W) → S.row (B₁.value w) (B₂.value w) ≡ defect (fst w)
    formula (d , p) = T.Null.formula d (cong π p) (q d)
