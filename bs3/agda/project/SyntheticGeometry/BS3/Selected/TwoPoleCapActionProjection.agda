{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TwoPoleCapActionProjection where

-- Exact projections of complete cap-action composition.  The proof uses
-- the literal slice/composite transport cubes, retaining their chosen
-- square paths.  Whole cap-data coherence only changes the full action
-- witness before this explicit projection calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapCoherence as C
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as S
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SubstCommSliceComposition as Slice
import SyntheticGeometry.BS3.Selected.TransportProjectionCoherence as Transport

private variable ℓX ℓY ℓZ : Level

module North where
  Cell = S.North
  project : {X : Type ℓX} {z : T.Boundary X} → T.Caps z → Cell z
  project c = c .fst .fst

  map : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {z : T.Boundary X}
    → Cell z → Cell (T.post f z)
  map f {z = n , s , p , q} = R.map-square f

  change : {X : Type ℓX} {z w : T.Boundary X} → z ≡ w → Cell z → Cell w
  change = subst Cell
  read : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
    {z : T.Boundary X} {w : T.Boundary Y}
    → T.post f z ≡ w → Cell z → Cell w
  read f p c = change p (map f c)

  alpha : {X : Type ℓX} {z w : T.Boundary X} (p : z ≡ w) (c : T.Caps z)
    → project (subst T.Caps p c) ≡ change p (project c)
  alpha p c = sym (substCommSlice T.Caps Cell (λ _ → project) p c)

  map-change : {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
    {z w : T.Boundary X} (p : z ≡ w) (c : Cell z)
    → map g (change p c) ≡ change (cong (T.post g) p) (map g c)
  map-change g p c = sym (substCommSlice Cell (Cell ∘ T.post g) (λ _ → map g) p c)

  map-projection : {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
    {z w : T.Boundary X} (p : z ≡ w) (c : T.Caps z)
    → cong project (C.map-subst-slice g p c)
        ∙ alpha (cong (T.post g) p) (T.map-caps g c)
      ≡ cong (map g) (alpha p c) ∙ map-change g p (project c)
  map-projection g {z = z} {w} p c =
    sym (symDistr second mapped-first)
    ∙ cong sym (sym (Slice.compose T.Caps middle final
        (λ _ → T.map-caps g) (λ _ → project) p c)
      ∙ Slice.compose T.Caps Cell final
        (λ _ → project) (λ _ → map g) p c)
    ∙ symDistr other-second other-first
    where
    middle = T.Caps ∘ T.post g
    final = Cell ∘ T.post g
    second = substCommSlice middle final (λ _ → project) p (T.map-caps g c)
    mapped-first = cong project (substCommSlice T.Caps middle (λ _ → T.map-caps g) p c)
    other-second = substCommSlice Cell final (λ _ → map g) p (project c)
    other-first = cong (map g) (substCommSlice T.Caps Cell (λ _ → project) p c)

  module Steps {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
    {z w : T.Boundary X} {v : T.Boundary Y}
    (p : z ≡ w) (q : T.post g w ≡ v) (c : T.Caps z) where

    mapped = C.map-subst-slice g p c
    gp = cong (T.post g) p
    start = T.map-caps g (subst T.Caps p c)
    middle = subst T.Caps gp (T.map-caps g c)
    finish = subst T.Caps (gp ∙ q) (T.map-caps g c)
    first = cong (subst T.Caps q) mapped
    second = sym (substComposite T.Caps gp q (T.map-caps g c))
    caps = first ∙ second
    square = cong (change q) (map-change g p (project c))
      ∙ sym (substComposite Cell gp q (map g (project c)))

    private
      a = cong project first
      b = cong project second
      end = alpha (gp ∙ q) (T.map-caps g c)
      aq = alpha q middle
      ap = alpha gp (T.map-caps g c)
      sc = sym (substComposite Cell gp q (map g (project c)))
      mp = cong project mapped
      begin = alpha q start
      source = alpha p c
      sm = map-change g p (project c)

      transport-composition : b ∙ end ≡ aq ∙ cong (change q) ap ∙ sc
      transport-composition = Transport.composition T.Caps Cell (λ _ → project)
        gp q (T.map-caps g c)

      outer-naturality : a ∙ aq ≡ begin ∙ cong (change q) mp
      outer-naturality = Square→compPath (λ t u → alpha q (mapped t) u)

    comparison : cong project caps ∙ alpha (gp ∙ q) (T.map-caps g c)
      ≡ alpha q start ∙ cong (read g q) (alpha p c) ∙ square
    comparison = cong (_∙ end) (congFunct project first second)
      ∙ sym (assoc a b end)
      ∙ cong (a ∙_) transport-composition
      ∙ assoc a aq (cong (change q) ap ∙ sc)
      ∙ cong (_∙ (cong (change q) ap ∙ sc)) outer-naturality
      ∙ sym (assoc begin (cong (change q) mp) (cong (change q) ap ∙ sc))
      ∙ cong (begin ∙_)
        (assoc (cong (change q) mp) (cong (change q) ap) sc
          ∙ cong (_∙ sc) (sym (congFunct (change q) mp ap))
          ∙ cong (λ r → cong (change q) r ∙ sc) (map-projection g p c)
          ∙ cong (_∙ sc) (congFunct (change q) (cong (map g) source) sm)
          ∙ sym (assoc (cong (read g q) source) (cong (change q) sm) sc))


  module Composition {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
    (f : X → Y) (g : Y → Z)
    {z : T.Boundary X} {w : T.Boundary Y} {v : T.Boundary Z}
    (p : T.post f z ≡ w) (q : T.post g w ≡ v) (c : T.Caps z) where
    module Step = Steps g p q (T.map-caps f c)
    tail = cong (subst T.Caps (Step.gp ∙ q)) (T.map-compose f g c)
    finish-alpha = alpha (Step.gp ∙ q) (T.map-caps (g ∘ f) c)

    private
      drop-tail : cong project tail ∙ finish-alpha
        ≡ alpha (Step.gp ∙ q) (T.map-caps g (T.map-caps f c))
      drop-tail = Square→compPath
          (λ t u → alpha (Step.gp ∙ q) (T.map-compose f g c t) u)
        ∙ sym (rUnit (alpha (Step.gp ∙ q) (T.map-caps g (T.map-caps f c))))

    canonical : cong project (C.action-compose-slice f g p q c) ∙ finish-alpha
      ≡ alpha q (T.map-caps g (T.action f p c))
        ∙ cong (read g q) (alpha p (T.map-caps f c)) ∙ Step.square
    canonical = cong (λ r → cong project r ∙ finish-alpha) (assoc Step.first Step.second tail)
      ∙ cong (_∙ finish-alpha) (congFunct project Step.caps tail)
      ∙ sym (assoc (cong project Step.caps) (cong project tail) finish-alpha)
      ∙ cong (cong project Step.caps ∙_) drop-tail
      ∙ Step.comparison

    original : cong project (T.action-compose f g p q c) ∙ finish-alpha
      ≡ alpha q (T.map-caps g (T.action f p c))
        ∙ cong (read g q) (alpha p (T.map-caps f c)) ∙ Step.square
    original = cong (λ r → cong project r ∙ finish-alpha)
        (sym (C.action-compose-coherence f g p q c))
      ∙ canonical


module South where
  Cell = S.South
  project : {X : Type ℓX} {z : T.Boundary X} → T.Caps z → Cell z
  project c = c .snd .fst

  map : {X : Type ℓX} {Y : Type ℓY} (f : X → Y) {z : T.Boundary X}
    → Cell z → Cell (T.post f z)
  map f {z = n , s , p , q} = R.map-square f

  change : {X : Type ℓX} {z w : T.Boundary X} → z ≡ w → Cell z → Cell w
  change = subst Cell
  read : {X : Type ℓX} {Y : Type ℓY} (f : X → Y)
    {z : T.Boundary X} {w : T.Boundary Y}
    → T.post f z ≡ w → Cell z → Cell w
  read f p c = change p (map f c)

  alpha : {X : Type ℓX} {z w : T.Boundary X} (p : z ≡ w) (c : T.Caps z)
    → project (subst T.Caps p c) ≡ change p (project c)
  alpha p c = sym (substCommSlice T.Caps Cell (λ _ → project) p c)

  map-change : {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
    {z w : T.Boundary X} (p : z ≡ w) (c : Cell z)
    → map g (change p c) ≡ change (cong (T.post g) p) (map g c)
  map-change g p c = sym (substCommSlice Cell (Cell ∘ T.post g) (λ _ → map g) p c)

  map-projection : {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
    {z w : T.Boundary X} (p : z ≡ w) (c : T.Caps z)
    → cong project (C.map-subst-slice g p c)
        ∙ alpha (cong (T.post g) p) (T.map-caps g c)
      ≡ cong (map g) (alpha p c) ∙ map-change g p (project c)
  map-projection g {z = z} {w} p c =
    sym (symDistr second mapped-first)
    ∙ cong sym (sym (Slice.compose T.Caps middle final
        (λ _ → T.map-caps g) (λ _ → project) p c)
      ∙ Slice.compose T.Caps Cell final
        (λ _ → project) (λ _ → map g) p c)
    ∙ symDistr other-second other-first
    where
    middle = T.Caps ∘ T.post g
    final = Cell ∘ T.post g
    second = substCommSlice middle final (λ _ → project) p (T.map-caps g c)
    mapped-first = cong project (substCommSlice T.Caps middle (λ _ → T.map-caps g) p c)
    other-second = substCommSlice Cell final (λ _ → map g) p (project c)
    other-first = cong (map g) (substCommSlice T.Caps Cell (λ _ → project) p c)

  module Steps {X : Type ℓX} {Y : Type ℓY} (g : X → Y)
    {z w : T.Boundary X} {v : T.Boundary Y}
    (p : z ≡ w) (q : T.post g w ≡ v) (c : T.Caps z) where

    mapped = C.map-subst-slice g p c
    gp = cong (T.post g) p
    start = T.map-caps g (subst T.Caps p c)
    middle = subst T.Caps gp (T.map-caps g c)
    finish = subst T.Caps (gp ∙ q) (T.map-caps g c)
    first = cong (subst T.Caps q) mapped
    second = sym (substComposite T.Caps gp q (T.map-caps g c))
    caps = first ∙ second
    square = cong (change q) (map-change g p (project c))
      ∙ sym (substComposite Cell gp q (map g (project c)))

    private
      a = cong project first
      b = cong project second
      end = alpha (gp ∙ q) (T.map-caps g c)
      aq = alpha q middle
      ap = alpha gp (T.map-caps g c)
      sc = sym (substComposite Cell gp q (map g (project c)))
      mp = cong project mapped
      begin = alpha q start
      source = alpha p c
      sm = map-change g p (project c)

      transport-composition : b ∙ end ≡ aq ∙ cong (change q) ap ∙ sc
      transport-composition = Transport.composition T.Caps Cell (λ _ → project)
        gp q (T.map-caps g c)

      outer-naturality : a ∙ aq ≡ begin ∙ cong (change q) mp
      outer-naturality = Square→compPath (λ t u → alpha q (mapped t) u)

    comparison : cong project caps ∙ alpha (gp ∙ q) (T.map-caps g c)
      ≡ alpha q start ∙ cong (read g q) (alpha p c) ∙ square
    comparison = cong (_∙ end) (congFunct project first second)
      ∙ sym (assoc a b end)
      ∙ cong (a ∙_) transport-composition
      ∙ assoc a aq (cong (change q) ap ∙ sc)
      ∙ cong (_∙ (cong (change q) ap ∙ sc)) outer-naturality
      ∙ sym (assoc begin (cong (change q) mp) (cong (change q) ap ∙ sc))
      ∙ cong (begin ∙_)
        (assoc (cong (change q) mp) (cong (change q) ap) sc
          ∙ cong (_∙ sc) (sym (congFunct (change q) mp ap))
          ∙ cong (λ r → cong (change q) r ∙ sc) (map-projection g p c)
          ∙ cong (_∙ sc) (congFunct (change q) (cong (map g) source) sm)
          ∙ sym (assoc (cong (read g q) source) (cong (change q) sm) sc))

  module Composition {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
    (f : X → Y) (g : Y → Z)
    {z : T.Boundary X} {w : T.Boundary Y} {v : T.Boundary Z}
    (p : T.post f z ≡ w) (q : T.post g w ≡ v) (c : T.Caps z) where
    module Step = Steps g p q (T.map-caps f c)
    tail = cong (subst T.Caps (Step.gp ∙ q)) (T.map-compose f g c)
    finish-alpha = alpha (Step.gp ∙ q) (T.map-caps (g ∘ f) c)

    private
      drop-tail : cong project tail ∙ finish-alpha
        ≡ alpha (Step.gp ∙ q) (T.map-caps g (T.map-caps f c))
      drop-tail = Square→compPath
          (λ t u → alpha (Step.gp ∙ q) (T.map-compose f g c t) u)
        ∙ sym (rUnit (alpha (Step.gp ∙ q) (T.map-caps g (T.map-caps f c))))

    canonical : cong project (C.action-compose-slice f g p q c) ∙ finish-alpha
      ≡ alpha q (T.map-caps g (T.action f p c))
        ∙ cong (read g q) (alpha p (T.map-caps f c)) ∙ Step.square
    canonical = cong (λ r → cong project r ∙ finish-alpha) (assoc Step.first Step.second tail)
      ∙ cong (_∙ finish-alpha) (congFunct project Step.caps tail)
      ∙ sym (assoc (cong project Step.caps) (cong project tail) finish-alpha)
      ∙ cong (cong project Step.caps ∙_) drop-tail
      ∙ Step.comparison

    original : cong project (T.action-compose f g p q c) ∙ finish-alpha
      ≡ alpha q (T.map-caps g (T.action f p c))
        ∙ cong (read g q) (alpha p (T.map-caps f c)) ∙ Step.square
    original = cong (λ r → cong project r ∙ finish-alpha)
        (sym (C.action-compose-coherence f g p q c))
      ∙ canonical
