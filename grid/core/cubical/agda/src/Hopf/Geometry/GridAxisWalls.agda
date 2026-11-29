{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridAxisWalls where

-- Actual coordinate walls and their clipped rectangular rooms.
-- Positive means the high endpoint; negative means the low endpoint.
open import Cubical.Foundations.Prelude hiding (empty; lower)
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Nat.Order as O
import Cubical.Data.FinData as F
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.List using (List; []; _∷_; length)
open import Cubical.Data.Unit using (Unit; tt; Unit*; tt*)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.Geometry.GridCells as Cells
open Cells using (Cell; LineCell; vertex; head; tail; coordinate; line-set; line-discrete)
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridBoundary using (Boundary; boundary-prop; boundary-dec; boundary-down)
open import Hopf.Geometry.GridBoxCuts using (head-box)
import Hopf.Geometry.GridBoxAssembly as Boxes
import Hopf.Geometry.GridWallRegions as Walls

module Construction (C : Type₀) (FaceC : C → C → Type₀) (N : ℕ) (positiveN : 0 O.< N) where
  module W = Walls.Construction C FaceC
  open W

  LineRespects : (C → LineCell N) → Type₀
  LineRespects a = {p q : C} → FaceC p q → Cells.LineFace (a p) (a q)

  Respects : {n : ℕ} → (C → Cell N n) → Type₀
  Respects a = {p q : C} → FaceC p q → Cells.Face (a p) (a q)

  line-facet : (a : C → LineCell N) → LineRespects a → Side → Region
  holds (line-facet a sub s) p = a p ≡ vertex (endpoint N s)
  prop (line-facet a sub s) p = line-set N _ _
  dec (line-facet a sub s) p = line-discrete N (a p) (vertex (endpoint N s))
  down (line-facet a sub s) {p} {q} h eq = point-member-is-vertex (endpoint N s) (a p)
    (line-member-down (point-bounds (endpoint N s)) (sub h)
      (vertex-is-point-member (endpoint N s) (a q) eq))

  coordinate-wall : (a : C → LineCell N) → LineRespects a → FacetPair
  positive (coordinate-wall a sub) = line-facet a sub high
  negative (coordinate-wall a sub) = line-facet a sub low
  opposed (coordinate-wall a sub) p h l = O.¬-<-zero
    (subst (0 O.<_) (sym (cong Cells.lower (sym l ∙ h) ∙ F.toFromId N)) positiveN)

  coordinate-walls : (n : ℕ) (a : C → Cell N n) → Respects a → List FacetPair
  coordinate-walls zero a sub = []
  coordinate-walls (suc n) a sub =
    coordinate-wall (λ p → head (a p)) (λ h → fst (sub h)) ∷
    coordinate-walls n (λ p → tail (a p)) (λ h → snd (sub h))

  coordinate-wall-count : (n : ℕ) (a : C → Cell N n) (sub : Respects a) →
    length (coordinate-walls n a sub) ≡ n
  coordinate-wall-count zero a sub = refl
  coordinate-wall-count (suc n) a sub =
    cong suc (coordinate-wall-count n (λ p → tail (a p)) (λ h → snd (sub h)))

  cube-box : (n : ℕ) → Box N n
  cube-box zero ()
  cube-box (suc n) = head-box (full-bounds N) (cube-box n)

  cube-member : {n : ℕ} (p : Cell N n) → Member (cube-box n) p
  cube-member {zero} p ()
  cube-member {suc n} p F.zero = line-full (head p)
  cube-member {suc n} p (F.suc i) = cube-member (tail p) i

  box-region : {n : ℕ} (a : C → Cell N n) → Respects a → Box N n → Region
  holds (box-region a sub b) p = Member b (a p)
  prop (box-region a sub b) p = member-prop b (a p)
  dec (box-region a sub b) p = member-dec b (a p)
  down (box-region a sub b) h = member-down b (sub h)

  boundary-region : {n : ℕ} (a : C → Cell N n) → Respects a → Region
  holds (boundary-region a sub) p = Boundary (a p)
  prop (boundary-region a sub) p = boundary-prop (a p)
  dec (boundary-region a sub) p = boundary-dec (a p)
  down (boundary-region a sub) h = boundary-down (sub h)

  private
    tail-boundary : {n : ℕ} (p : Cell N (suc n)) → Boundary (tail p) → Boundary p
    tail-boundary p = PT.map λ { (i , s , h) → F.suc i , s , h }

  support-to-boundary : (n : ℕ) (a : C → Cell N n) (sub : Respects a) (p : C) →
    holds (wall-support (coordinate-walls n a sub)) p → Boundary (a p)
  support-to-boundary zero a sub p = Empty.rec*
  support-to-boundary (suc n) a sub p = PT.rec (boundary-prop (a p)) λ
    { (inl inner) → PT.rec (boundary-prop (a p))
        (λ { (inl old) → tail-boundary (a p)
                (support-to-boundary n (λ q → tail (a q)) (λ h → snd (sub h)) p old)
           ; (inr highFace) → PT.∣ F.zero , high , highFace ∣₁ }) inner
    ; (inr lowFace) → PT.∣ F.zero , low , lowFace ∣₁
    }

  private
    facet-to-support : (n : ℕ) (a : C → Cell N n) (sub : Respects a)
      (p : C) (i : F.Fin n) (s : Side) → Facet i s (a p) →
      holds (wall-support (coordinate-walls n a sub)) p
    facet-to-support zero a sub p ()
    facet-to-support (suc n) a sub p F.zero high h = PT.∣ inl PT.∣ inr h ∣₁ ∣₁
    facet-to-support (suc n) a sub p F.zero low h = PT.∣ inr h ∣₁
    facet-to-support (suc n) a sub p (F.suc i) s h = PT.∣ inl PT.∣ inl
      (facet-to-support n (λ q → tail (a q)) (λ f → snd (sub f)) p i s h) ∣₁ ∣₁

  boundary-to-support : (n : ℕ) (a : C → Cell N n) (sub : Respects a) (p : C) →
    Boundary (a p) → holds (wall-support (coordinate-walls n a sub)) p
  boundary-to-support n a sub p = PT.rec (prop (wall-support (coordinate-walls n a sub)) p)
    λ { (i , s , h) → facet-to-support n a sub p i s h }

  full-walls-to-boundary : (n : ℕ) (a : C → Cell N n) (sub : Respects a) →
    Inclusion (walls (coordinate-walls n a sub) full) (boundary-region a sub)
  full-walls-to-boundary n a sub p h = support-to-boundary n a sub p (snd h)

  boundary-to-full-walls : (n : ℕ) (a : C → Cell N n) (sub : Respects a) →
    Inclusion (boundary-region a sub) (walls (coordinate-walls n a sub) full)
  boundary-to-full-walls n a sub p h = tt* , boundary-to-support n a sub p h

  Matches : Region → (C → Type₀) → Type₀
  Matches b P = (p : C) → (holds b p → P p) × (P p → holds b p)

  private
    join-member : {n : ℕ} (b : Bounds N) (bs : Box N n) (p : Cell N (suc n)) →
      LineMember b (head p) → Member bs (tail p) → Member (head-box b bs) p
    join-member b bs p h t F.zero = h
    join-member b bs p h t (F.suc i) = t i

  all-rectangular-clips : ∀ {ℓQ} (n : ℕ) (Q : Region → Type ℓQ)
    (a : C → Cell N n) (sub : Respects a) (prefix : C → Type₀) (b : Region) →
    Matches b (λ p → prefix p × Member (cube-box n) (a p)) →
    ((d : Region) (r : Box N n) → Matches d (λ p → prefix p × Member r (a p)) → Q d) →
    AllClips Q (coordinate-walls n a sub) b
  all-rectangular-clips zero Q a sub prefix b matches test = clips-empty (test b (cube-box zero) matches)
  all-rectangular-clips (suc n) Q a sub prefix b matches test = clips-step
    (go b (full-bounds N) unchanged-match)
    (go (clip b (positive headWall)) (point-bounds (endpoint N high)) (signed-match high))
    (go (clip b (negative headWall)) (point-bounds (endpoint N low)) (signed-match low))
    where
    aHead : C → LineCell N
    aHead p = head (a p)
    aTail : C → Cell N n
    aTail p = tail (a p)
    subHead : LineRespects aHead
    subHead h = fst (sub h)
    subTail : Respects aTail
    subTail h = snd (sub h)
    headWall : FacetPair
    headWall = coordinate-wall aHead subHead

    go : (d : Region) (r : Bounds N) →
      Matches d (λ p → (prefix p × LineMember r (aHead p)) × Member (cube-box n) (aTail p)) →
      AllClips Q (coordinate-walls n aTail subTail) d
    go d r match = all-rectangular-clips n Q aTail subTail
      (λ p → prefix p × LineMember r (aHead p)) d match λ e suffix he →
        test e (head-box r suffix) λ p →
          (λ x → let value = fst (he p) x in
            fst (fst value) , join-member r suffix (a p) (snd (fst value)) (snd value)) ,
          (λ x → snd (he p) ((fst x , snd x F.zero) , λ i → snd x (F.suc i)))

    unchanged-match : Matches b
      (λ p → (prefix p × LineMember (full-bounds N) (aHead p)) × Member (cube-box n) (aTail p))
    unchanged-match p =
      (λ x → let value = fst (matches p) x in
        (fst value , snd value F.zero) , λ i → snd value (F.suc i)) ,
      (λ x → snd (matches p) (fst (fst x) ,
        join-member (full-bounds N) (cube-box n) (a p) (snd (fst x)) (snd x)))

    signed-match : (s : Side) → Matches (clip b (line-facet aHead subHead s))
      (λ p → (prefix p × LineMember (point-bounds (endpoint N s)) (aHead p)) × Member (cube-box n) (aTail p))
    signed-match s p =
      (λ x → let value = fst (matches p) (fst x) in
        (fst value , vertex-is-point-member (endpoint N s) (aHead p) (snd x)) ,
        λ i → snd value (F.suc i)) ,
      (λ x → snd (matches p)
        (fst (fst x) , join-member (full-bounds N) (cube-box n) (a p) (line-full (aHead p)) (snd x)) ,
        point-member-is-vertex (endpoint N s) (aHead p) (snd (fst x)))

  record BoxPresentation {n : ℕ} (a : C → Cell N n) (b : Region) : Type₀ where
    field
      box : Box N n
      intoBox : (p : C) → holds b p → Member box (a p)
      fromBox : (p : C) → Member box (a p) → holds b p
      assembled : Boxes.Assembly box
  open BoxPresentation public

  -- Every one of the three compatible choices at each distinct coordinate
  -- has an actual nonempty box presentation.  The witness is kept opaque
  -- to avoid expanding all choices in later conversion.
  abstract
    full-room-clips : (n : ℕ) (a : C → Cell N n) (sub : Respects a) →
      AllClips (BoxPresentation a) (coordinate-walls n a sub) full
    full-room-clips n a sub = all-rectangular-clips n (BoxPresentation a) a sub
      (λ _ → Unit) full
      (λ p → (λ _ → tt , cube-member (a p)) , (λ _ → tt*))
      (λ d r matched → record
        { box = r
        ; intoBox = λ p h → snd (fst (matched p) h)
        ; fromBox = λ p m → snd (matched p) (tt , m)
        ; assembled = Boxes.assemble n r
        })
