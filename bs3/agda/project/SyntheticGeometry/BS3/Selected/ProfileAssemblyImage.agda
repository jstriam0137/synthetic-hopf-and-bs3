{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblyImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
import SyntheticGeometry.BS3.Selected.SquareRebaseImageComposition as Compose
import SyntheticGeometry.BS3.Selected.DependentReadingDataPath as Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Image

private
  gather : ∀ {ℓ} {A : Type ℓ} {a b c d e f g : A}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e)
    (t : e ≡ f) (u : f ≡ g)
    → (p ∙ q ∙ r ∙ s ∙ t) ∙ u ≡ (p ∙ q) ∙ r ∙ s ∙ t ∙ u
  gather p q r s t u =
    sym (assoc p (q ∙ r ∙ s ∙ t) u)
    ∙ cong (p ∙_) (sym (assoc q (r ∙ s ∙ t) u))
    ∙ cong (λ x → p ∙ q ∙ x) (sym (assoc r (s ∙ t) u))
    ∙ cong (λ x → p ∙ q ∙ r ∙ x) (sym (assoc s t u))
    ∙ assoc p q (r ∙ s ∙ t ∙ u)

module Source {ℓ ℓ′ : Level} {X : Type ℓ} {Y : Type ℓ′}
  (f : X → Y) {n s : X} {x x′ : T.Frame n s}
  {y′ : T.Frame (f n) (f s)} (u : x ≡ x′)
  (common : T.map f x′ ≡ y′) (cell : T.Fill x) where
  module D = Data.Family (T.Fill {n = f n} {s = f s})

  mapped = Square.map-square f cell
  combined = cong (T.map f) u ∙ common
  prefix : T.read f common (T.change u cell) ≡ T.change combined mapped
  prefix = cong (T.change common) (T.map-change f u cell)
    ∙ T.compose-change (cong (T.map f) u) common mapped

  -- Compare the two readings before expanding their common prefix.
  compare : {final : T.Fill y′}
    {left right : T.read f common (T.change u cell) ≡ final}
    {a b : T.change combined mapped ≡ final}
    → left ≡ prefix ∙ a → right ≡ prefix ∙ b → a ≡ b → left ≡ right
  compare l r p = l ∙ cong (prefix ∙_) p ∙ sym r

  module Ending {y : T.Frame (f n) (f s)} (i : T.map f x ≡ y) (v : y ≡ y′)
    {raw : T.Fill y} (reading : T.read f i cell ≡ raw)
    {final : T.Fill y′} (tail : T.change v raw ≡ final) where
    datum : D.Data (T.map f x , mapped) (y′ , final)
    datum = D.compose (i , reading) (v , tail)

    factor : (face : combined ≡ i ∙ v)
      → Image.image f u v i common face cell raw reading ∙ tail
        ≡ prefix ∙ cong (λ q → T.change q mapped) face ∙ snd datum
    factor face = gather (cong (T.change common) (T.map-change f u cell))
      (T.compose-change (cong (T.map f) u) common mapped)
      (cong (λ q → T.change q mapped) face)
      (substComposite T.Fill i v mapped) (cong (T.change v) reading) tail

-- Keep the entire ending datum as an argument when comparing two
-- readings. Opening its second projection after specialization would
-- force conversion through the composed cube and its rebase paths.
module Read {ℓ ℓ′ : Level} {X : Type ℓ} {Y : Type ℓ′}
  (f : X → Y) {n s : X} {x x′ : T.Frame n s}
  {y′ : T.Frame (f n) (f s)} (u : x ≡ x′)
  (common : T.map f x′ ≡ y′) (cell : T.Fill x) where
  module S = Source f u common cell
  abstract
    canonical : {final : T.Fill y′}
      (d : S.D.Data (T.map f x , S.mapped) (y′ , final)) (a : S.combined ≡ fst d)
      → T.read f common (T.change u cell) ≡ final
    canonical d a = S.prefix ∙ cong (λ q → T.change q S.mapped) a ∙ snd d

    accept : {final : T.Fill y′}
      (d : S.D.Data (T.map f x , S.mapped) (y′ , final)) (a : S.combined ≡ fst d)
      {left : T.read f common (T.change u cell) ≡ final}
      → left ≡ S.prefix ∙ cong (λ q → T.change q S.mapped) a ∙ snd d
      → left ≡ canonical d a
    accept d a p = p

    compare : {final : T.Fill y′}
      {left right : T.read f common (T.change u cell) ≡ final}
      {d e : S.D.Data (T.map f x , S.mapped) (y′ , final)}
      (p : d ≡ e) (a : S.combined ≡ fst d) (b : S.combined ≡ fst e)
      → a ∙ cong fst p ≡ b
      → left ≡ canonical d a → right ≡ canonical e b → left ≡ right
    compare {d = d} {e = e} p a b face l r = S.compare l r
      (Path.Family.based T.Fill {d = d} {e = e} p a b face)

-- Match the public image and face of a two-map diagram exactly.
-- Expand its raw reading γ here, while all faces are still variables.
-- This leaves only the inputs of the sequential reading in the
-- ending datum, independent of the full two-map route.
module Route {ℓX ℓY ℓZ : Level} {X : Type ℓX} {Y : Type ℓY} {Z : Type ℓZ}
  (f : X → Y) (g : Y → Z) {n s : X}
  {x x′ : T.Frame n s} {y y′ : T.Frame (f n) (f s)}
  {z z′ : T.Frame (g (f n)) (g (f s))}
  (u : x ≡ x′) (v : y ≡ y′) (w : z ≡ z′)
  (i : T.map f x ≡ y) (i′ : T.map f x′ ≡ y′)
  (j : T.map g y ≡ z) (j′ : T.map g y′ ≡ z′)
  (h : cong (T.map f) u ∙ i′ ≡ i ∙ v)
  (k : cong (T.map g) v ∙ j′ ≡ j ∙ w)
  (cell : T.Fill x) (mid : T.Fill y) (raw : T.Fill z)
  (α : T.read f i cell ≡ mid) (β : T.read g j mid ≡ raw)
  (common : T.map (g ∘ f) x′ ≡ z′)
  (δ : T.chain f g i′ j′ ≡ common)
  {final : T.Fill z′} (last : T.change w raw ≡ final) where
  private
    module D = Compose.Diagram f g u v w i i′ j j′ h k cell mid raw α β using (module Common)
    module C = D.Common common δ last using (image; face)
    module S = Source (g ∘ f) u common cell
    direct : T.read (g ∘ f) (T.chain f g i j) cell ≡ raw
    direct = sym (T.sequential f g i j cell) ∙ cong (T.read g j) α ∙ β
    module End = S.Ending (T.chain f g i j) w direct last
    module R = Read (g ∘ f) u common cell
  factor : C.image ≡ R.canonical End.datum C.face
  factor = R.accept End.datum C.face (End.factor C.face)
