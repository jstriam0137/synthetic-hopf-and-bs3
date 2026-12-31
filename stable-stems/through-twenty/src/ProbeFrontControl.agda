{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontControl where

-- The low comparison and the fixed input nullhomotopy determine
-- the ninth slot up to precisely the ambiguity allowed upstairs.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)

private module ProbeNinthMark where
  -- Normalize the ninth nullhomotopy against the m-comparison.
  -- The resulting degree-63 ambiguity is invisible to the probe.

  open import Cubical.Foundations.GroupoidLaws
  import EMTrackClass

  private module EMTrackCalibration where
    -- A test on W can fix a track on U up to its reading. Agreement
    -- of the reference tracks need only be checked after restriction.
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
    open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
    open import PointwiseAdem using (E)
    open import EMTrackTest using (module At; module F)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using
      (ΩEM+1→EM-gen; EM→ΩEM+1-gen; EM→ΩEM+1→EM-gen)

    private
      cancel : (i j : Bool) → false ≡ i F.+ j → i ≡ j
      cancel false false _ = refl
      cancel true true _ = refl
      cancel false true e = e
      cancel true false e = sym e

    module On (k : ℕ) {U W : Pointed₀} (u : W →∙ U)
        (χ : AbGroupHom (H W (suc k)) Scalars) where
      n = suc k
      B = E (suc n)
      module D = EMTrackClass.At ℤ/2 k using (module On; class; natural; pointed; δ)
      module A = D.On U using (Track; difference)
      module R = D.On W using (Track; before; difference)
      open At.On k W χ using (read; compose; zero-bit)
      private
        abstract
          loop : {x y : B} (p : x ≡ y) (a : E n) → D.δ p (p ∙ EM→ΩEM+1-gen n y a) ≡ a
          loop {y = y} p a = cong (ΩEM+1→EM-gen n y)
            (assoc (sym p) p (EM→ΩEM+1-gen n y a) ∙ cong (_∙ EM→ΩEM+1-gen n y a) (lCancel p)
              ∙ sym (lUnit (EM→ΩEM+1-gen n y a))) ∙ EM→ΩEM+1→EM-gen n y a

          reverse : {a b : typ W → B} (p q : R.Track a b) → read q p ≡ read p q
          reverse p q = cancel (read q p) (read p q) (sym (zero-bit q) ∙ compose q p q)

      pull : {a b : typ U → B} → A.Track a b → R.Track (λ w → a (fst u w)) (λ w → b (fst u w))
      pull h w = h (fst u w)

      module For {a b : typ U → B}
          (p : R.Track (λ w → a (fst u w)) (λ w → b (fst u w))) where
        Good : A.Track a b → Type
        Good h = read p (pull h) ≡ false
        abstract
          choose : (v : U →∙ K n) → fst χ (coHomFun∙ n u ∣ v ∣₂) ≡ true →
            A.Track a b → Σ[ h ∈ A.Track a b ] Good h
          choose v live h = select (read p (pull h)) refl
            where
            h′ : A.Track a b
            h′ x = h x ∙ EM→ΩEM+1-gen n (b x) (fst v x)
            flip : read (pull h) (pull h′) ≡ true
            flip = cong (fst χ) (cong (D.class W) (funExt λ w → loop (pull h w) (fst v (fst u w)))
              ∙ D.pointed W (v ∘∙ u)) ∙ live
            select : (i : Bool) → read p (pull h) ≡ i → Σ[ g ∈ A.Track a b ] Good g
            select false e = h , e
            select true e = h′ , compose p (pull h) (pull h′) ∙ cong₂ F._+_ e flip

        module Along {V : Pointed₀} (r : V →∙ W)
            (kernel : (z : fst (H W n)) → coHomFun∙ n r z ≡ 0ₕ∙ n → fst χ z ≡ false)
            {a′ : typ U → B} (s : A.Track a a′)
            (q : R.Track (λ w → a′ (fst u w)) (λ w → b (fst u w)))
            (match : (v : typ V) → let w = fst r v in
              PathP (λ i → s (fst u w) i ≡ b (fst u w)) (p w) (q w)) where
          moved : A.Track a′ b → A.Track a b
          moved g x = s x ∙ g x
          private
            q′ : R.Track (λ w → a (fst u w)) (λ w → b (fst u w))
            q′ w = pull s w ∙ q w
            abstract
              same : read p q′ ≡ false
              same = kernel (R.difference p q′) (sym (D.natural r (λ w → D.δ (p w) (q′ w)))
                ∙ cong (D.class V) (funExt λ x → cong (D.δ (p (fst r x))) (sym (leaves x)))
                ∙ D.On.zero V (λ v → p (fst r v)))
                where
                leaves : (x : typ V) → p (fst r x) ≡ q′ (fst r x)
                leaves x = sym (fromPathP (symP (match x))) ∙ fromPathP (compPath-filler' (pull s (fst r x)) (q (fst r x)))
          abstract
            agree : (h : A.Track a b) (g : A.Track a′ b) → Good h → read q (pull g) ≡ false →
              fst χ (coHomFun∙ n u (A.difference h (moved g))) ≡ false
            agree h g e f = cong (fst χ) (sym (D.natural u (λ x → D.δ (h x) (moved g x))))
              ∙ compose (pull h) p (pull (moved g))
              ∙ cong₂ F._+_ (reverse p (pull h) ∙ e)
                (compose p q′ (pull (moved g)) ∙ cong₂ F._+_ same (cong (fst χ) (R.before (pull s) q (pull g)) ∙ f))

  private module EMTrackPromotion where
    -- Applying a Steenrod square to the two tracks and then using
    -- the same nullhomotopy sends their difference to its square.
    -- The two sources may vary along a prescribed path.
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import PointwiseAdem using (E)
    open import EMTrackTest using (module At; module F)
    import EMTrackSquares

    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
    open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)

    module On (k i : ℕ) (U : Pointed₀) where
      module A = EMTrackClass.At.On ℤ/2 k U using (Track; difference)
      module B = EMTrackClass.At.On ℤ/2 (k + i) U using (Track; after; difference)
      module S = EMTrackSquares.On k i U using (lift-track; measured; map)
      n = suc k
      module At-map (t : typ U → E (suc n)) (r : S.map t ≡ (λ _ → pt (K (suc n + i)))) where
        up : {a : typ U → E (suc n)} → A.Track a t → B.Track (S.map a) (λ _ → pt (K (suc n + i)))
        up h x = S.lift-track h x ∙ cong (λ j → j x) r

        module Along {a b : typ U → E (suc n)} (s : A.Track a b)
            (h : A.Track a t) (g : A.Track b t) where
          moved : A.Track a t
          moved x = s x ∙ g x
          shift : B.Track (S.map a) (λ _ → pt (K (suc n + i)))
          shift x = S.lift-track s x ∙ up g x
          abstract
            square : B.difference (up h) shift ≡ SqRed⁺ n i (A.difference h moved)
            square = cong (B.difference (up h)) (funExt λ x →
              assoc (S.lift-track s x) (S.lift-track g x) (cong (λ j → j x) r)
              ∙ cong (_∙ cong (λ j → j x) r) (sym (cong-∙ (Sq⁺ (suc n) i) (s x) (g x))))
              ∙ B.after (S.lift-track h) (S.lift-track moved) (λ x → cong (λ j → j x) r)
              ∙ S.measured h moved

  open import Cubical.Data.Unit using (tt)
  open import ChosenProbe using (c; reads)
  open import ProbeWideMark using (W; to-U; character)
  import ProbePlusMeasurements

  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  open import ProbeProjectiveRestriction using (W′; restrict; kernel)
  open import PointwiseProbeNull using (input; ninth)
  open import ProbeWideMark using (null)

  import ProbeWideSelect

  module P = ProbePlusMeasurements.On c reads using (U⁺; character; agrees)
  open P using (U⁺)
  module A = EMTrackCalibration.On 58 to-U character using (module For)
  module J = EMTrackPromotion.On.At-map 58 4 U⁺ (fst input) (cong fst ninth) using (up; module Along)
  module B = EMTrackClass.At.On ℤ/2 62 U⁺ using (difference)
  module L = ProbeWideSelect.For (fst P.character) P.agrees using (reads⁺)

  module Over (E : Type) (m : E → typ (K 60)) (target : typ W → E)
      (base : (w : typ W) → m (target w) ≡ pt (K 60)) where
    Map = typ U⁺ → E
    Across : Map → Type
    Across g = (w : typ W) → g (fst to-U w) ≡ target w
    module At-map (g : Map) (p : Across g) where
      Track = (x : typ U⁺) → m (g x) ≡ fst input x
      ref : (w : typ W) → m (g (fst to-U w)) ≡ fst input (fst to-U w)
      ref w = cong m (p w) ∙ base w ∙ sym (λ i → fst (null i) w)
      module Cal = A.For {a = λ x → m (g x)} {b = fst input} ref using (Good; choose; module Along)
      Marked = Σ[ h ∈ Track ] Cal.Good h
      normalize : Track → Marked
      normalize = Cal.choose ProbeWideSelect.source ProbeWideSelect.live
      path : Marked → (x : typ U⁺) → Sq⁺ 60 4 (m (g x)) ≡ pt (K 64)
      path h = J.up {a = λ x → m (g x)} (fst h)

    module Compare (g g′ : Map) (p : Across g) (p′ : Across g′)
        (s : (x : typ U⁺) → g x ≡ g′ x)
        (agree : (v : typ W′) → let w = fst restrict v in
          PathP (λ i → s (fst to-U w) i ≡ target w) (p w) (p′ w)) where
      module D = At-map g p using (module Cal; Marked; path)
      module D′ = At-map g′ p′ using (Marked; path; ref)
      d : (x : typ U⁺) → m (g x) ≡ m (g′ x)
      d x = cong m (s x)
      private
        module N = D.Cal.Along restrict kernel {a′ = λ x → m (g′ x)} d D′.ref
          (λ v i → let w = fst restrict v in cong m (agree v i) ∙ base w ∙ sym (λ j → fst (null j) w))
          using (agree; moved)
      abstract
        quiet : (h : D.Marked) (h′ : D′.Marked) → fst P.character
          (B.difference (D.path h) (λ x → cong (Sq⁺ 60 4) (d x) ∙ D′.path h′ x)) ≡ false
        quiet h h′ = cong (fst P.character) (J.Along.square {a = λ x → m (g x)} {b = λ x → m (g′ x)} d (fst h) (fst h′))
          ∙ sym (L.reads⁺ (EMTrackClass.At.On.difference ℤ/2 58 U⁺ (fst h) (N.moved (fst h′))))
          ∙ N.agree (fst h) (fst h′) (snd h) (snd h′)

open import Cubical.Data.Unit using (tt)
open import StableTower using (T₁₂)
import StableTimeline
import TwentyRelativeStage as Stage
open import ChosenProbe using (c; reads)
open import ProbeWideMark using (W; to-U)
import ProbePlusMeasurements

open import ProbeProjectiveRestriction using (W′; restrict)

import ProbeNinthComparison
import ProbeSeventhSphere
import ProbeFrontNull
import ProbeFrontPath
import MarkedLowStage
import ProbeUpperAlignment

module P = ProbePlusMeasurements.On c reads using (U⁺; character)
open P using (U⁺)

module Over (t : T₁₂) where
  open StableTimeline.Over t using (X₃; o₃)
  open MarkedLowStage.Over X₃ o₃ using (low; cut; module C)
  open ProbeFrontPath.Over t using (β; tail)
  open ProbeSeventhSphere.Over t using (Reach)
  open ProbeNinthComparison.Over t using (Base; Core; module Change)
  Y = C.next
  open ProbeUpperAlignment.On C.F.q using (part)

  target : typ W → typ Base
  target w = fst β (fst tail w)
  m : typ Base → typ (K 60)
  m a = fst C.m (fst a)
  at : (U⁺ →∙ Y) → typ U⁺ → typ Base
  at g x = fst cut (fst g x)
  route : (y y′ : typ Y) → Core y y′ → fst cut y ≡ fst cut y′
  route y y′ e i = fst (fst e i) , λ j → snd e (0 , tt) tt i j , snd e (1 , tt) tt i j

  module At (reach : Reach) where
    module A = ProbeNinthMark.Over (typ Base) m target (ProbeFrontNull.Over.on-W t reach)
      using (Across; module At-map; module Compare)
    module On (g : U⁺ →∙ Y) (p : A.Across (at g)) where
      module N = A.At-map (at g) p using (Marked; Track; normalize; path)
      Here = Σ[ h ∈ N.Marked ] ((x : typ U⁺) → part (fst g x) (9 , tt) ≡ N.path h x)

    module Compare (g g′ : U⁺ →∙ Y) (p : A.Across (at g)) (p′ : A.Across (at g′))
        (e : (x : typ U⁺) → Core (fst g x) (fst g′ x)) where
      s : (x : typ U⁺) → at g x ≡ at g′ x
      s x = route (fst g x) (fst g′ x) (e x)
      Match = (v : typ W′) → let w = fst restrict v in
        PathP (λ i → s (fst to-U w) i ≡ target w) (p w) (p′ w)
      abstract
        quiet : Match → On.Here g p → On.Here g′ p′ → Change.Quiet g g′ e
        quiet d (h , r) (h′ , r′) = (λ i → fst P.character
          (ProbeNinthMark.B.difference (λ x → r x i)
            (λ x → cong (λ z → fst C.F.q z (9 , tt)) (fst (e x)) ∙ r′ x i)))
          ∙ A.Compare.quiet (at g) (at g′) p p′ s d h h′
