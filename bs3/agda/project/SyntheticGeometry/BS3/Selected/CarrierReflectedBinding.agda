{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedBinding where

-- The last source-panel marking is matched to the exact native incoming
-- gauge.  All path-composition and meridian calibration witnesses remain
-- explicit; contractibility is used only for the fibrant source interval.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierReflectedGeometry as Geometry
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere
  using (Interval; mirror; interval-contr)

private
  variable ℓ : Level
  join-tail : {X : Type ℓ} {a b c d e f : X}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ f)
    → p ∙ ((q ∙ r ∙ s) ∙ t) ≡ (p ∙ q) ∙ r ∙ (s ∙ t)
  join-tail p q r s t = cong (p ∙_) (sym (assoc q (r ∙ s) t))
    ∙ cong (λ u → p ∙ q ∙ u) (sym (assoc r s t))
    ∙ assoc p q (r ∙ s ∙ t)

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module Source = Panel.Motion input
  module Original = Source.Chart A B e k
  module I = Induced.Reading input A B e k
  module M = Image.Reading input A B e k
  module G = Geometry.Motion input B k
  module L = U.Longitude A B e
  g : {p q : J.inl true ≡ J.inl {B = L.Native.Q} false}
    → p ≡ q → cong L.read2 p ≡ cong L.read2 q
  g = cong (cong L.read2)

  Labels : Interval → Type₀
  Labels i = cong L.read (G.At.eta i)
    ∙ Original.value-read (mirror i)
    ∙ Canonical.mirror-natural (invEq e k) i
    ≡ L.reflected (Original.value i) ∙ cong S.invSusp (Original.value-read i)

  private
    labels-north : Labels S.north
    labels-north = cong (λ p → p ∙ refl ∙ refl)
        (congFunct L.read (refl {x = J.inl false}) refl ∙ sym (rUnit refl))
      ∙ assoc refl refl refl

  labels : (i : Interval) → Labels i
  labels i = subst Labels (interval-contr .snd i) labels-north

  module At (i : Interval) where
    value other : L.Native.Q
    value = Original.value i
    other = Original.value (mirror i)
    eta : L.Native.mirror value ≡ other
    eta = G.At.eta i
    mapped : cong M.F.E.chart (sym (Source.incoming i))
      ≡ cong M.F.E.chart (Source.leg (mirror i))
    mapped = G.At.mapped i
    outgoing : cong M.F.E.chart (Source.leg (mirror i)) ≡ U.arc other
    outgoing = M.F.At.outgoing (Panel.index (mirror i))
    ending : cong M.F.E.chart (sym (Source.incoming i)) ≡ U.arc (L.Native.mirror value)
    ending = G.At.end i
    move : U.arc (L.Native.mirror value) ≡ U.arc other
    move = cong U.arc eta
    cal : L.read other ≡ M.ch (mirror i)
    cal = Original.value-read (mirror i)
    reflection : M.ch (mirror i) ≡ S.invSusp (M.ch i)
    reflection = Canonical.mirror-natural (invEq e k) i
    tail : S.merid (L.read other) ≡ S.merid (S.invSusp (M.ch i))
    tail = cong S.merid (cal ∙ reflection)

    private
      edge-natural : g move ∙ L.edge other
        ≡ L.edge (L.Native.mirror value) ∙ cong S.merid (cong L.read eta)
      edge-natural = Square→compPath (λ t u → L.edge (eta t) u)

      source-reading : cong (cong M.f) (Source.reflected-mark i) ∙ M.final-read i
        ≡ g (mapped ∙ outgoing) ∙ L.edge other ∙ tail
      source-reading = join-tail (g mapped) (g outgoing) (L.edge other)
          (cong S.merid cal) (cong S.merid reflection)
        ∙ cong (λ p → p ∙ L.edge other ∙ (cong S.merid cal ∙ cong S.merid reflection))
          (sym (congFunct (cong L.read2) mapped outgoing))
        ∙ cong (λ p → g (mapped ∙ outgoing) ∙ L.edge other ∙ p)
          (sym (congFunct S.merid cal reflection))

      native-reading : g (ending ∙ move) ∙ L.edge other ∙ tail ≡ M.At.incoming i
      native-reading = cong (λ p → p ∙ L.edge other ∙ tail)
          (congFunct (cong L.read2) ending move)
        ∙ sym (assoc (g ending) (g move) (L.edge other ∙ tail))
        ∙ cong (g ending ∙_) (assoc (g move) (L.edge other) tail)
        ∙ cong (λ p → g ending ∙ p ∙ tail) edge-natural
        ∙ cong (g ending ∙_) (sym (assoc (L.edge (L.Native.mirror value))
          (cong S.merid (cong L.read eta)) tail))
        ∙ cong (λ p → g ending ∙ L.edge (L.Native.mirror value) ∙ p)
          (sym (congFunct S.merid (cong L.read eta) (cal ∙ reflection)))
        ∙ cong (λ p → g ending ∙ L.edge (L.Native.mirror value) ∙ cong S.merid p) (labels i)

    image : cong (cong M.f) (Source.reflected-mark i) ∙ M.final-read i
      ≡ M.At.incoming i
    image = source-reading
      ∙ cong (λ p → g p ∙ L.edge other ∙ tail) (G.At.image i)
      ∙ native-reading

    -- The original witness above is unchanged.  Its two complete higher
    -- inputs are exposed here for exact pole substitutions.
    native-reading-with : Labels i
      → g (ending ∙ move) ∙ L.edge other ∙ tail ≡ M.At.incoming i
    native-reading-with label = cong (λ p → p ∙ L.edge other ∙ tail)
        (congFunct (cong L.read2) ending move)
      ∙ sym (assoc (g ending) (g move) (L.edge other ∙ tail))
      ∙ cong (g ending ∙_) (assoc (g move) (L.edge other) tail)
      ∙ cong (λ p → g ending ∙ p ∙ tail) edge-natural
      ∙ cong (g ending ∙_) (sym (assoc (L.edge (L.Native.mirror value))
        (cong S.merid (cong L.read eta)) tail))
      ∙ cong (λ p → g ending ∙ L.edge (L.Native.mirror value) ∙ p)
        (sym (congFunct S.merid (cong L.read eta) (cal ∙ reflection)))
      ∙ cong (λ p → g ending ∙ L.edge (L.Native.mirror value) ∙ cong S.merid p) label

    image-with : mapped ∙ outgoing ≡ ending ∙ move → Labels i
      → cong (cong M.f) (Source.reflected-mark i) ∙ M.final-read i ≡ M.At.incoming i
    image-with geometry label = source-reading
      ∙ cong (λ p → g p ∙ L.edge other ∙ tail) geometry
      ∙ native-reading-with label

    image-exact : image-with (G.At.image i) (labels i) ≡ image
    image-exact = refl

  reflected : (i : Interval)
    → cong (cong M.f) (Source.reflected-mark i) ∙ M.final-read i ≡ M.At.incoming i
  reflected = At.image
