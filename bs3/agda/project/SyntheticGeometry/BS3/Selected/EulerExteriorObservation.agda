{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.EulerExteriorObservation where

-- Observe a whole meridian family, including its two endpoints.  The
-- actual axial-composition and reflection homotopies are read as paths
-- in this total observation space, retaining the complete strip square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not; isSetBool)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
open import SyntheticGeometry.BS3.Selected.Circle hiding (negative)
import SyntheticGeometry.BS3.Selected.EulerHopfInput as I
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations
import SyntheticGeometry.BS3.Selected.EulerEdgeCylinder as Cylinder
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as Uniform

module R = Rotations.Construction two-point-origin using (Zturn; Zmul; Xhalf; XZ; flip; module A; module R)

Observation : Type₀
Observation = Σ[ n ∈ S.Susp C ] Σ[ s ∈ S.Susp C ] (I.Q → n ≡ s)
observe : (I.Y → S.Susp C) → Observation
observe f = f (Jn.inl true) , f (Jn.inl false) , λ q → cong f (I.arc q)
pole : Bool → S.Susp C
pole b = I.read2 (Jn.inl b)
radius : (b : Bool) → C → pole b ≡ S.south
radius true c = S.merid c
radius false c = refl
radius-read : (b : Bool) (q : I.Q) → cong I.read2 (Jn.push b q) ≡ radius b (I.read q)
radius-read true q = refl
radius-read false q = refl

canonical : (Bool → Bool) → (I.Q → C) → Observation
canonical l γ = pole (l true) , pole (l false) , λ q → radius (l true) (γ q) ∙ sym (radius (l false) (γ q))

paint : (Bool → Bool) → (I.Q → I.Q) → I.Y → S.Susp C
paint l f z = I.read2 (Jn.join→ l f z)
paint-reading : (l : Bool → Bool) (f : I.Q → I.Q) → observe (paint l f) ≡ canonical l (I.read ∘ f)
paint-reading l f t = pole (l true) , pole (l false) , λ q →
  (congFunct (paint l f) (Jn.push true q) (sym (Jn.push false q))
    ∙ cong₂ _∙_ (radius-read (l true) (f q)) (cong sym (radius-read (l false) (f q)))) t

parameter : {c d : C} (p : c ≡ d)
  → cong (λ c → observe (paint (λ b → b) (R.A.rotate c))) p
      ∙ paint-reading (λ b → b) (R.A.rotate d)
    ≡ paint-reading (λ b → b) (R.A.rotate c)
      ∙ cong (λ c → canonical (λ b → b) (I.read ∘ R.A.rotate c)) p
parameter p = Square→compPath (λ t u → paint-reading (λ b → b) (R.A.rotate (p t)) u)

module Fusion (a b : C) where
  family : I → I.Y → S.Susp C
  family t z = I.read2 (R.Zmul a b z t)
  angles : I → I.Q → C
  angles t q = I.read (R.A.multiply-action a b q t)
  reading : (t : I) → observe (family t) ≡ canonical (λ b → b) (angles t)
  reading t u = S.north , S.south , λ q →
    congFunct (family t) (Jn.push true q) (sym (Jn.push false q)) u
  strip : (λ t → observe (family t)) ∙ reading i1
    ≡ reading i0 ∙ (λ t → canonical (λ b → b) (angles t))
  strip = Square→compPath (λ t u → reading t u)

module Cross (p a : C) where
  family : I → I.Y → S.Susp C
  family t z = I.read2 (R.Zturn p (R.XZ a z t))
  point : I → I.Q → I.Q
  point t q = R.A.rotate p (R.R.mirror-rotate a q t)
  angles : I → I.Q → C
  angles t q = I.read (point t q)
  reading : (t : I) → observe (family t) ≡ canonical R.flip (angles t)
  reading t u = pole (R.flip true) , pole (R.flip false) , λ q →
    (congFunct (family t) (Jn.push true q) (sym (Jn.push false q))
      ∙ cong₂ _∙_ (radius-read (R.flip true) (point t q))
        (cong sym (radius-read (R.flip false) (point t q)))) u
  strip : (λ t → observe (family t)) ∙ reading i1
    ≡ reading i0 ∙ (λ t → canonical R.flip (angles t))
  strip = Square→compPath (λ t u → reading t u)

module ReflectedFusion (a b : C) where
  family : I → I.Y → S.Susp C
  family t z = I.read2 (R.Zmul a b (R.Xhalf z) t)
  point : I → I.Q → I.Q
  point t q = R.A.multiply-action a b (R.R.mirror q) t
  angles : I → I.Q → C
  angles t q = I.read (point t q)
  reading : (t : I) → observe (family t) ≡ canonical R.flip (angles t)
  reading t u = pole (R.flip true) , pole (R.flip false) , λ q →
    (congFunct (family t) (Jn.push true q) (sym (Jn.push false q))
      ∙ cong₂ _∙_ (radius-read (R.flip true) (point t q))
        (cong sym (radius-read (R.flip false) (point t q)))) u
  strip : (λ t → observe (family t)) ∙ reading i1
    ≡ reading i0 ∙ (λ t → canonical R.flip (angles t))
  strip = Square→compPath (λ t u → reading t u)


-- A path in this total space records the entire exterior map homotopy
-- together with its actual longitude reading at every intermediate map.
Coordinates : Type₀
Coordinates = (Bool → Bool) × (I.Q → C)
canonical-coordinates : Coordinates → Observation
canonical-coordinates (l , γ) = canonical l γ
Chart : Type₀
Chart = Σ[ f ∈ (I.Y → S.Susp C) ] Σ[ c ∈ Coordinates ]
  (observe f ≡ canonical-coordinates c)
chart-map : Chart → I.Y → S.Susp C
chart-map c = c .fst
chart-coordinates : Chart → Coordinates
chart-coordinates c = c .snd .fst
chart-mark : (c : Chart) → observe (chart-map c) ≡ canonical-coordinates (chart-coordinates c)
chart-mark c = c .snd .snd

chart-strip : {x y : Chart} (p : x ≡ y)
  → cong observe (cong chart-map p) ∙ chart-mark y
    ≡ chart-mark x ∙ cong canonical-coordinates (cong chart-coordinates p)
chart-strip p = Square→compPath (λ t u → chart-mark (p t) u)

coordinates-fixed : {l : Bool → Bool} {γ δ : I.Q → C}
  (p : (l , γ) ≡ (l , δ))
  → p ≡ (λ t → l , p t .snd)
coordinates-fixed {l} p u t = isSetΠ (λ _ → isSetBool) l l (cong fst p) refl u t , p t .snd

module Pieces (a b : C) where
  module P = Cylinder.Pieces a b
    using (p; s; before; correction; raw-after; finish; after; real; imaginary)
  module U = Uniform.Transverse Bool using (X; sign)

  pre-phase : I → I.Y → S.Susp C
  pre-phase t z = I.read2 (R.Zturn (Rotations.phase-sum a b (~ t)) z)
  pre-phase-point : I → I.Q → I.Q
  pre-phase-point t = R.A.rotate (Rotations.phase-sum a b (~ t))
  pre-phase-chart : I → Chart
  pre-phase-chart t = pre-phase t , ((λ v → v) , I.read ∘ pre-phase-point t) ,
    paint-reading (λ v → v) (pre-phase-point t)

  fusion : I → I.Y → S.Susp C
  fusion t z = I.read2 (R.Zmul P.p P.s z t)
  fusion-point : I → I.Q → I.Q
  fusion-point t q = R.A.multiply-action P.p P.s q t
  fusion-chart : I → Chart
  fusion-chart t = fusion t , ((λ v → v) , I.read ∘ fusion-point t) ,
    (λ u → S.north , S.south , λ q →
      (congFunct (fusion t) (Jn.push true q) (sym (Jn.push false q))
        ∙ cong₂ _∙_ (radius-read true (fusion-point t q))
          (cong sym (radius-read false (fusion-point t q)))) u)

  before-chart : pre-phase-chart i0 ≡ fusion-chart i1
  before-chart = (λ t → pre-phase-chart t) ∙ (λ t → fusion-chart t)

  before-computes : (z : I.Y) → cong (λ c → chart-map c z) before-chart ≡ P.before z
  before-computes z = congFunct (λ c → chart-map c z)
    (λ t → pre-phase-chart t) (λ t → fusion-chart t)

  correct : I → I.Y → S.Susp C
  correct t z = I.read2 (R.Zturn P.p (U.X (U.sign (~ t)) (R.Zturn P.s z)))
  correct-point : I → I.Q → I.Q
  correct-point t q = R.A.rotate P.p (Jn.join→ (U.sign (~ t)) (λ v → v) (R.A.rotate P.s q))
  correct-chart : I → Chart
  correct-chart t = correct t , (U.sign (~ t) , I.read ∘ correct-point t) ,
    (λ u → pole (U.sign (~ t) true) , pole (U.sign (~ t) false) , λ q →
      (congFunct (correct t) (Jn.push true q) (sym (Jn.push false q))
        ∙ cong₂ _∙_ (radius-read (U.sign (~ t) true) (correct-point t q))
          (cong sym (radius-read (U.sign (~ t) false) (correct-point t q)))) u)

  cross : I → I.Y → S.Susp C
  cross t z = I.read2 (R.Zturn P.p (R.XZ P.s z t))
  cross-point : I → I.Q → I.Q
  cross-point t q = R.A.rotate P.p (R.R.mirror-rotate P.s q t)
  cross-chart : I → Chart
  cross-chart t = cross t , (R.flip , I.read ∘ cross-point t) ,
    (λ u → pole (R.flip true) , pole (R.flip false) , λ q →
      (congFunct (cross t) (Jn.push true q) (sym (Jn.push false q))
        ∙ cong₂ _∙_ (radius-read (R.flip true) (cross-point t q))
          (cong sym (radius-read (R.flip false) (cross-point t q)))) u)

  unfuse : I → I.Y → S.Susp C
  unfuse t z = I.read2 (R.Zmul P.p (conjugate P.s) (R.Xhalf z) (~ t))
  unfuse-point : I → I.Q → I.Q
  unfuse-point t q = R.A.multiply-action P.p (conjugate P.s) (R.R.mirror q) (~ t)
  unfuse-chart : I → Chart
  unfuse-chart t = unfuse t , (R.flip , I.read ∘ unfuse-point t) ,
    (λ u → pole (R.flip true) , pole (R.flip false) , λ q →
      (congFunct (unfuse t) (Jn.push true q) (sym (Jn.push false q))
        ∙ cong₂ _∙_ (radius-read (R.flip true) (unfuse-point t q))
          (cong sym (radius-read (R.flip false) (unfuse-point t q)))) u)

  post-phase : I → I.Y → S.Susp C
  post-phase t z = I.read2 (R.Zturn (Rotations.phase-difference a b t) (R.Xhalf z))
  post-phase-point : I → I.Q → I.Q
  post-phase-point t q = R.A.rotate (Rotations.phase-difference a b t) (R.R.mirror q)
  post-phase-chart : I → Chart
  post-phase-chart t = post-phase t , (R.flip , I.read ∘ post-phase-point t) ,
    (λ u → pole (R.flip true) , pole (R.flip false) , λ q →
      (congFunct (post-phase t) (Jn.push true q) (sym (Jn.push false q))
        ∙ cong₂ _∙_ (radius-read (R.flip true) (post-phase-point t q))
          (cong sym (radius-read (R.flip false) (post-phase-point t q)))) u)

  final : I → I.Y → S.Susp C
  final t z = I.read2 (R.Zturn (multiply b b) (U.X (U.sign t) z))
  final-point : I → I.Q → I.Q
  final-point t q = R.A.rotate (multiply b b) (Jn.join→ (U.sign t) (λ v → v) q)
  final-chart : I → Chart
  final-chart t = final t , (U.sign t , I.read ∘ final-point t) ,
    (λ u → pole (U.sign t true) , pole (U.sign t false) , λ q →
      (congFunct (final t) (Jn.push true q) (sym (Jn.push false q))
        ∙ cong₂ _∙_ (radius-read (U.sign t true) (final-point t q))
          (cong sym (radius-read (U.sign t false) (final-point t q)))) u)

  after-chart : correct-chart i0 ≡ final-chart i1
  after-chart = (λ t → correct-chart t) ∙
    ((λ t → cross-chart t) ∙ (λ t → unfuse-chart t) ∙ (λ t → post-phase-chart t)) ∙
    (λ t → final-chart t)

  after-computes : (z : I.Y) → cong (λ c → chart-map c z) after-chart ≡ P.after z
  after-computes z = congFunct ev (λ t → correct-chart t) (post ∙ (λ t → final-chart t))
    ∙ cong (sym (P.correction z) ∙_) (congFunct ev post (λ t → final-chart t))
    ∙ cong (λ r → sym (P.correction z) ∙ r ∙ P.finish z)
      (congFunct ev (λ t → cross-chart t) ((λ t → unfuse-chart t) ∙ (λ t → post-phase-chart t))
        ∙ cong (cong ev (λ t → cross-chart t) ∙_)
          (congFunct ev (λ t → unfuse-chart t) (λ t → post-phase-chart t)))
    where
    ev : Chart → S.Susp C
    ev c = chart-map c z
    post : cross-chart i0 ≡ post-phase-chart i1
    post = (λ t → cross-chart t) ∙ (λ t → unfuse-chart t) ∙ (λ t → post-phase-chart t)

-- Exact normalized observations of the two actual exterior homotopies.
-- Only the finite sign coordinate is contracted.  The entire longitude
-- path remains a path of maps into the untruncated circle.
module Normalized where
  -- Use the inverse of the complete positive trim, retaining its
  -- inverse-distribution square.  This chooses a coherent auxiliary
  -- negative row mark without changing either endpoint observation.
  inverse-trim : {X : Type₀} {x y : X} (p : x ≡ y)
    → refl ∙ sym p ≡ sym p
  inverse-trim p = sym (symDistr p refl) ∙ cong sym (sym (rUnit p))

  inverse-trim-coherence : {X : Type₀} {x y : X} (p : x ≡ y)
    → symDistr p refl ∙ inverse-trim p ≡ cong sym (sym (rUnit p))
  inverse-trim-coherence p = compPathl-cancel (symDistr p refl) _

  positive : (I.Q → C) → Observation
  positive γ = S.north , S.south , λ q → S.merid (γ q)
  negative : (I.Q → C) → Observation
  negative γ = S.south , S.north , λ q → sym (S.merid (γ q))
  positive-cal : (γ : I.Q → C) → canonical (λ v → v) γ ≡ positive γ
  positive-cal γ t = S.north , S.south , λ q → rUnit (S.merid (γ q)) (~ t)
  negative-cal : (γ : I.Q → C) → canonical not γ ≡ negative γ
  negative-cal γ t = S.south , S.north , λ q → inverse-trim (S.merid (γ q)) t

  strip-extend : {X : Type₀} {a b c d c′ d′ : X}
    (p : a ≡ b) (m : a ≡ c) (n : b ≡ d) (q : c ≡ d)
    → p ∙ n ≡ m ∙ q
    → (u : c ≡ c′) (v : d ≡ d′) (r : c′ ≡ d′)
    → q ∙ v ≡ u ∙ r
    → p ∙ (n ∙ v) ≡ (m ∙ u) ∙ r
  strip-extend p m n q h u v r k = assoc p n v
    ∙ cong (_∙ v) h ∙ sym (assoc m q v)
    ∙ cong (m ∙_) k ∙ assoc m u r

  cancel-mark : {X : Type₀} {a b c d : X}
    (p : a ≡ b) (m : a ≡ c) (n : b ≡ d) (q : c ≡ d)
    → p ∙ n ≡ m ∙ q → sym m ∙ p ∙ n ≡ q
  cancel-mark p m n q h = cong (sym m ∙_) h ∙ compPathl-cancel (sym m) q

  fixed-strip : (f g : I.Y → S.Susp C) (l : Bool → Bool) (γ δ : I.Q → C)
    (m : observe f ≡ canonical l γ) (n : observe g ≡ canonical l δ)
    (p : (f , (l , γ) , m) ≡ (g , (l , δ) , n))
    → cong observe (cong chart-map p) ∙ n
      ≡ m ∙ (λ t → canonical l (chart-coordinates (p t) .snd))
  fixed-strip f g l γ δ m n p = chart-strip p
    ∙ cong (m ∙_) (cong (cong canonical-coordinates)
        (coordinates-fixed (cong chart-coordinates p)))

fixed-observation : (n s : S.Susp C) → (I.Q → n ≡ s) → Observation
fixed-observation n s γ = n , s , γ

fixed-compose : (n s : S.Susp C) {α β γ : I.Q → n ≡ s}
  (p : α ≡ β) (q : β ≡ γ)
  → cong (fixed-observation n s) p ∙ cong (fixed-observation n s) q
    ≡ (λ t → fixed-observation n s (λ z → (cong (λ f → f z) p ∙ cong (λ f → f z) q) t))
fixed-compose n s p q = sym (congFunct (fixed-observation n s) p q)
  ∙ cong (cong (fixed-observation n s)) pointwise
  where
  pointwise : p ∙ q ≡ (λ t z → (cong (λ f → f z) p ∙ cong (λ f → f z) q) t)
  pointwise u t z = congFunct (λ f → f z) p q u t

module ReadExterior (a b : C) where
  module E = Pieces a b
    using (pre-phase-chart; fusion-chart; correct-chart; final-chart;
      before-chart; after-chart; before-computes; after-computes)
  module P = Cylinder.Pieces a b using (before; after; real; imaginary; p; s)
  open Normalized

  before-angle : I → I.Q → C
  before-angle t = chart-coordinates (E.before-chart t) .snd
  after-angle : I → I.Q → C
  after-angle t = chart-coordinates (E.after-chart t) .snd

  before-map-path : cong chart-map E.before-chart ≡ funExt P.before
  before-map-path u t z = E.before-computes z u t
  after-map-path : cong chart-map E.after-chart ≡ funExt P.after
  after-map-path u t z = E.after-computes z u t

  first : observe P.real ≡ positive (before-angle i0)
  first = chart-mark (E.pre-phase-chart i0) ∙ positive-cal (before-angle i0)
  enter : observe (λ z → I.read2 (R.Zturn P.p (R.Zturn P.s z))) ≡ positive (before-angle i1)
  enter = chart-mark (E.fusion-chart i1) ∙ positive-cal (before-angle i1)
  exit : observe (chart-map (E.correct-chart i0)) ≡ negative (after-angle i0)
  exit = chart-mark (E.correct-chart i0) ∙ negative-cal (after-angle i0)
  last : observe P.imaginary ≡ negative (after-angle i1)
  last = chart-mark (E.final-chart i1) ∙ negative-cal (after-angle i1)

  before-strip : cong observe (funExt P.before) ∙ enter
    ≡ first ∙ (λ t → positive (before-angle t))
  before-strip = cong (λ v → cong observe v ∙ enter) (sym before-map-path)
    ∙ strip-extend _ _ _ _
      (fixed-strip _ _ (λ v → v) _ _ _ _ E.before-chart)
      (positive-cal (before-angle i0)) (positive-cal (before-angle i1)) _
      (Square→compPath (λ t u → positive-cal (before-angle t) u))

  after-strip : cong observe (funExt P.after) ∙ last
    ≡ exit ∙ (λ t → negative (after-angle t))
  after-strip = cong (λ v → cong observe v ∙ last) (sym after-map-path)
    ∙ strip-extend _ _ _ _
      (fixed-strip _ _ not _ _ _ _ E.after-chart)
      (negative-cal (after-angle i0)) (negative-cal (after-angle i1)) _
      (Square→compPath (λ t u → negative-cal (after-angle t) u))

  before-normalized : sym first ∙ cong observe (funExt P.before) ∙ enter
    ≡ (λ t → positive (before-angle t))
  before-normalized = cancel-mark _ first enter _ before-strip
  after-normalized : sym exit ∙ cong observe (funExt P.after) ∙ last
    ≡ (λ t → negative (after-angle t))
  after-normalized = cancel-mark _ exit last _ after-strip


  first-raw : (q : I.Q) → cong P.real (I.arc q)
    ≡ S.merid (before-angle i0 q) ∙ refl
  first-raw q u = chart-mark (E.pre-phase-chart i0) u .snd .snd q
  enter-raw : (q : I.Q) → cong (λ z → I.read2 (R.Zturn P.p (R.Zturn P.s z))) (I.arc q)
    ≡ S.merid (before-angle i1 q) ∙ refl
  enter-raw q u = chart-mark (E.fusion-chart i1) u .snd .snd q
  exit-raw : (q : I.Q) → cong (chart-map (E.correct-chart i0)) (I.arc q)
    ≡ refl ∙ sym (S.merid (after-angle i0 q))
  exit-raw q u = chart-mark (E.correct-chart i0) u .snd .snd q
  last-raw : (q : I.Q) → cong P.imaginary (I.arc q)
    ≡ refl ∙ sym (S.merid (after-angle i1 q))
  last-raw q u = chart-mark (E.final-chart i1) u .snd .snd q

  first-edge : (q : I.Q) → cong P.real (I.arc q) ≡ S.merid (before-angle i0 q)
  first-edge q = first-raw q ∙ sym (rUnit (S.merid (before-angle i0 q)))
  enter-edge : (q : I.Q) → cong (λ z → I.read2 (R.Zturn P.p (R.Zturn P.s z))) (I.arc q)
    ≡ S.merid (before-angle i1 q)
  enter-edge q = enter-raw q ∙ sym (rUnit (S.merid (before-angle i1 q)))
  exit-edge : (q : I.Q) → cong (chart-map (E.correct-chart i0)) (I.arc q)
    ≡ sym (S.merid (after-angle i0 q))
  exit-edge q = exit-raw q ∙ inverse-trim (S.merid (after-angle i0 q))
  last-edge : (q : I.Q) → cong P.imaginary (I.arc q) ≡ sym (S.merid (after-angle i1 q))
  last-edge q = last-raw q ∙ inverse-trim (S.merid (after-angle i1 q))

  fixed-first : observe P.real ≡ positive (before-angle i0)
  fixed-first t = S.north , S.south , λ q → first-edge q t
  fixed-enter : observe (λ z → I.read2 (R.Zturn P.p (R.Zturn P.s z))) ≡ positive (before-angle i1)
  fixed-enter t = S.north , S.south , λ q → enter-edge q t
  fixed-exit : observe (chart-map (E.correct-chart i0)) ≡ negative (after-angle i0)
  fixed-exit t = S.south , S.north , λ q → exit-edge q t
  fixed-last : observe P.imaginary ≡ negative (after-angle i1)
  fixed-last t = S.south , S.north , λ q → last-edge q t

  first-fixed : first ≡ fixed-first
  first-fixed = fixed-compose S.north S.south (funExt first-raw)
    (λ t q → rUnit (S.merid (before-angle i0 q)) (~ t))
  enter-fixed : enter ≡ fixed-enter
  enter-fixed = fixed-compose S.north S.south (funExt enter-raw)
    (λ t q → rUnit (S.merid (before-angle i1 q)) (~ t))
  exit-fixed : exit ≡ fixed-exit
  exit-fixed = fixed-compose S.south S.north (funExt exit-raw)
    (λ t q → inverse-trim (S.merid (after-angle i0 q)) t)
  last-fixed : last ≡ fixed-last
  last-fixed = fixed-compose S.south S.north (funExt last-raw)
    (λ t q → inverse-trim (S.merid (after-angle i1 q)) t)

  before-fixed : sym fixed-first ∙ cong observe (funExt P.before) ∙ fixed-enter
    ≡ (λ t → positive (before-angle t))
  before-fixed = (λ u → sym (first-fixed (~ u)) ∙ cong observe (funExt P.before) ∙ enter-fixed (~ u))
    ∙ before-normalized
  after-fixed : sym fixed-exit ∙ cong observe (funExt P.after) ∙ fixed-last
    ≡ (λ t → negative (after-angle t))
  after-fixed = (λ u → sym (exit-fixed (~ u)) ∙ cong observe (funExt P.after) ∙ last-fixed (~ u))
    ∙ after-normalized
