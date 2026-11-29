{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.EulerEdgeCylinder where

-- The original Euler edge splits into its two actual exterior paths and
-- the unchanged transverse motion.  The complete naturality cube of
-- this decomposition is retained before any longitude normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (Bool; not)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
open import SyntheticGeometry.BS3.Selected.Circle
import SyntheticGeometry.BS3.Selected.ProjectiveRotations as Rotations
import SyntheticGeometry.BS3.Selected.EulerHopfInput as Input
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as Uniform

private
  variable ℓ ℓ′ : Level

map-five : {X : Type ℓ} {Y : Type ℓ′} (f : X → Y) {a b c d e z : X}
  (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ z)
  → cong f (p ∙ q ∙ r ∙ s ∙ t)
    ≡ cong f p ∙ cong f q ∙ cong f r ∙ cong f s ∙ cong f t
map-five f p q r s t = congFunct f p (q ∙ r ∙ s ∙ t)
  ∙ cong (cong f p ∙_) (congFunct f q (r ∙ s ∙ t))
  ∙ cong (λ v → cong f p ∙ cong f q ∙ v) (congFunct f r (s ∙ t))
  ∙ cong (λ v → cong f p ∙ cong f q ∙ cong f r ∙ v) (congFunct f s t)

private
  cancel : {X : Type ℓ} {a b c d : X} (p : a ≡ b) (q : b ≡ c) (r : b ≡ d)
    → (p ∙ q) ∙ (sym q ∙ r) ≡ p ∙ r
  cancel p q r = sym (assoc p q (sym q ∙ r))
    ∙ cong (p ∙_) (assoc q (sym q) r ∙ cong (_∙ r) (rCancel q) ∙ sym (lUnit r))

insert : {X : Type ℓ} {n x y y′ s s′ : X}
  (pre : n ≡ x) (mid : x ≡ y) (corr : y ≡ y′) (central : x ≡ y′)
  → central ≡ mid ∙ corr → (post : y ≡ s) → (finish : s ≡ s′)
  → (pre ∙ mid ∙ post) ∙ finish ≡ pre ∙ central ∙ sym corr ∙ post ∙ finish
insert pre mid corr central law post finish = sym (assoc pre (mid ∙ post) finish)
  ∙ cong (pre ∙_) (sym (assoc mid post finish))
  ∙ sym (cong (pre ∙_)
    (cong (_∙ (sym corr ∙ post ∙ finish)) law ∙ cancel mid corr (post ∙ finish)))

cylinder : {X : Type ℓ} {Y : Type ℓ′} {f g : X → Y}
  (h : (z : X) → f z ≡ g z) {x y : X} (r : x ≡ y)
  → Square (cong f r) (cong g r) (h x) (h y)
cylinder h r i j = h (r j) i

module R = Rotations.Construction two-point-origin
  using (Zturn; Zmul; Xhalf; XZ; Xsweep; edge; euler)
module U = Uniform.Transverse Bool using (X; sign; move)

Y = Input.Y
read = Input.read2
motion : (z : Y) → z ≡ U.X not z
motion z = sym (U.move z)
adjust : (z : Y) → R.Xhalf z ≡ U.X not z
adjust z = cong (λ f → U.X f z) U.sign
core-motion : (z : Y) → motion z ≡ sym (R.Xsweep z) ∙ adjust z
core-motion z = symDistr (cong (λ f → U.X f z) (sym U.sign)) (R.Xsweep z)

module Pieces (a b : C) where
  p = multiply a b
  s = multiply a (conjugate b)
  real : Y → S.Susp C
  real z = read (R.Zturn (multiply a a) z)
  imaginary : Y → S.Susp C
  imaginary z = read (R.Zturn (multiply b b) (U.X not z))
  before : (z : Y) → real z ≡ read (R.Zturn p (R.Zturn s z))
  before z = cong read (cong (λ c → R.Zturn c z) (sym (Rotations.phase-sum a b)))
    ∙ cong read (R.Zmul p s z)
  middle : (z : Y) → read (R.Zturn p (R.Zturn s z)) ≡ read (R.Zturn p (R.Xhalf (R.Zturn s z)))
  middle z = cong (read ∘ R.Zturn p) (sym (R.Xsweep (R.Zturn s z)))
  correction : (z : Y) → read (R.Zturn p (R.Xhalf (R.Zturn s z))) ≡ read (R.Zturn p (U.X not (R.Zturn s z)))
  correction z = cong (read ∘ R.Zturn p) (adjust (R.Zturn s z))
  central : (z : Y) → read (R.Zturn p (R.Zturn s z)) ≡ read (R.Zturn p (U.X not (R.Zturn s z)))
  central z = cong (read ∘ R.Zturn p) (motion (R.Zturn s z))
  selected-motion : (z : Y) → central z ≡ middle z ∙ correction z
  selected-motion z = cong (cong (read ∘ R.Zturn p)) (core-motion (R.Zturn s z))
    ∙ congFunct (read ∘ R.Zturn p) (sym (R.Xsweep (R.Zturn s z))) (adjust (R.Zturn s z))
  raw-after : (z : Y) → read (R.Zturn p (R.Xhalf (R.Zturn s z)))
    ≡ read (R.Zturn (multiply b b) (R.Xhalf z))
  raw-after z = cong (read ∘ R.Zturn p) (R.XZ s z)
    ∙ cong read (sym (R.Zmul p (conjugate s) (R.Xhalf z)))
    ∙ cong read (cong (λ c → R.Zturn c (R.Xhalf z)) (Rotations.phase-difference a b))
  finish : (z : Y) → read (R.Zturn (multiply b b) (R.Xhalf z)) ≡ imaginary z
  finish z = cong (read ∘ R.Zturn (multiply b b)) (adjust z)
  after : (z : Y) → read (R.Zturn p (U.X not (R.Zturn s z))) ≡ imaginary z
  after z = sym (correction z) ∙ raw-after z ∙ finish z

  distributed : (z : Y) → cong read (R.edge a b z) ≡ before z ∙ middle z ∙ raw-after z
  distributed z = map-five read u v w q t
    ∙ cong (λ h → cong read u ∙ cong read v ∙ h ∙ cong read q ∙ cong read t)
      (congFunct (read ∘ R.Zturn p) (sym (R.Xsweep (R.Zturn s z))) (R.XZ s z))
    ∙ cong (λ h → cong read u ∙ cong read v ∙ h)
      (sym (assoc (middle z) (cong (read ∘ R.Zturn p) (R.XZ s z))
        (cong read q ∙ cong read t)))
    ∙ assoc (cong read u) (cong read v) (middle z ∙ raw-after z)
    where
    u = cong (λ c → R.Zturn c z) (sym (Rotations.phase-sum a b))
    v = R.Zmul p s z
    w = cong (R.Zturn p) (sym (R.Xsweep (R.Zturn s z)) ∙ R.XZ s z)
    q = sym (R.Zmul p (conjugate s) (R.Xhalf z))
    t = cong (λ c → R.Zturn c (R.Xhalf z)) (Rotations.phase-difference a b)

  normalized-edge : (z : Y) → real z ≡ imaginary z
  normalized-edge z = cong read (R.edge a b z) ∙ finish z
  display : (z : Y) → normalized-edge z ≡ before z ∙ central z ∙ after z
  display z = cong (_∙ finish z) (distributed z)
    ∙ insert (before z) (middle z) (correction z) (central z)
      (selected-motion z) (raw-after z) (finish z)

  central-pasting : {x y : Y} (r : x ≡ y)
    → PathP (λ t → Square (cong real r) (cong imaginary r) (display x t) (display y t))
      (cylinder normalized-edge r)
      (cylinder (λ z → before z ∙ central z ∙ after z) r)
  central-pasting r t i j = display (r j) t i

normalized : Jn.join C C → Y → S.Susp C
normalized (Jn.inl a) z = read (R.Zturn (multiply a a) z)
normalized (Jn.inr b) z = read (R.Zturn (multiply (conjugate b) (conjugate b)) (U.X not z))
normalized (Jn.push a b i) z = Pieces.normalized-edge a (conjugate b) z i

recovers : (a : Jn.join C C) (z : Y) → read (R.euler a z) ≡ normalized a z
recovers (Jn.inl a) z = refl
recovers (Jn.inr b) z = Pieces.finish C-point (conjugate b) z
recovers (Jn.push a b i) z j = compPath→Square
  (lUnit (Pieces.normalized-edge a (conjugate b) z)) i j

actual-action : (a x : Jn.join C C) → Input.action a x ≡ normalized a (Input.input x)
actual-action a x = recovers a (Input.input x)
