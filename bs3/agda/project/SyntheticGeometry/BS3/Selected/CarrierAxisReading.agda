{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierAxisReading where

-- The two retained carrier leg gauges agree with the same circle
-- reader, including the complete two-dimensional comparison.  All
-- comparison homotopies and composition witnesses are kept explicitly.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Unit using (Unit)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.FunctorialConcatenation as F
import SyntheticGeometry.BS3.Selected.TransverseConeChart as Cone

private
  variable ℓ : Level
  splice : {X : Type ℓ} {a b c d e f : X}
    (a₁ : a ≡ b) (b₁ : a ≡ c) (c₁ : c ≡ d) (d₁ : d ≡ e)
    (m : b ≡ e) (u : e ≡ f) → b₁ ∙ (c₁ ∙ d₁) ≡ a₁ ∙ m
    → sym a₁ ∙ b₁ ∙ c₁ ∙ d₁ ∙ u ≡ m ∙ u
  splice a₁ b₁ c₁ d₁ m u law =
    cong (λ v → sym a₁ ∙ b₁ ∙ v) (assoc c₁ d₁ u)
    ∙ cong (sym a₁ ∙_) (assoc b₁ (c₁ ∙ d₁) u)
    ∙ assoc (sym a₁) (b₁ ∙ c₁ ∙ d₁) u
    ∙ cong (_∙ u) (cong (sym a₁ ∙_) law ∙ compPathl-cancel (sym a₁) m)

pole : Bool → S.Susp Unit
pole true = S.north
pole false = S.south

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module M = Panel.Motion input
  module R = M.Chart A B e k
  module L = U.Longitude A B e
  module Source = Cone.Chart Bool Bool Unit
  module Include = Cone.Include {A = Bool} {B = Bool} {C = B} {D = Unit} (λ _ → k)

  common : J.join Bool Bool → S.Susp (S.Susp A)
  common = R.map ∘ M.Draw.core

  module At (b : Bool) where
    p : J.inl true ≡ J.inr b
    p = J.push true b
    q : J.inr b ≡ J.inl false
    q = sym (J.push false b)
    v : J.join Bool Unit
    v = J.inl b
    r : J.inl true ≡ J.inr {A = Bool} v
    r = J.push true v
    s : J.inr {A = Bool} v ≡ J.inl false
    s = sym (J.push false v)

    comparison : I → Source.Nested → S.Susp (S.Susp A)
    comparison t z = L.read2 (Include.comparison z t)
    forward : cong (R.map ∘ Source.write) (r ∙ s) ≡ cong (L.read2 ∘ Include.nested) (r ∙ s)
    forward t j = comparison t ((r ∙ s) j)
    axis-natural : forward
        ∙ congFunct (L.read2 ∘ Include.nested) r s
      ≡ congFunct (R.map ∘ Source.write) r s
    axis-natural = Square→compPath (λ t u → congFunct (comparison t) r s u)
      ∙ sym (rUnit (congFunct (R.map ∘ Source.write) r s))

    map-write = cong (cong R.map) (congFunct Source.write r s)
    map-nested = cong (cong L.read2) (congFunct Include.nested r s)
    map-read = congFunct L.read2 (cong Include.nested r) (cong Include.nested s)
    map-edges = congFunct R.map (cong Source.write r) (cong Source.write s)
    end : (cong L.read2 (cong Include.nested r) ∙ cong L.read2 (cong Include.nested s))
      ≡ S.merid (L.read (J.inl b))
    end = sym (rUnit (S.merid (L.read (J.inl b))))

    composition : forward ∙ (map-nested ∙ map-read)
      ≡ map-write ∙ map-edges
    composition = cong (forward ∙_) (sym (F.composition Include.nested L.read2 r s))
      ∙ axis-natural ∙ F.composition Source.write R.map r s

    reading : cong R.map (cong Source.write r ∙ cong Source.write s)
      ≡ S.merid (L.read (J.inl b))
    reading = sym map-write ∙ forward ∙ map-nested ∙ L.edge (J.inl b) ∙ refl

    reads-direct : reading ≡ map-edges ∙ end
    reads-direct = cong (λ x → sym map-write ∙ forward ∙ map-nested ∙ x)
        (sym (rUnit (map-read ∙ end)))
      ∙ splice map-write (forward) map-nested map-read map-edges end composition

    link : cong common (p ∙ q) ≡ cong R.map (cong M.Draw.core p ∙ cong M.Draw.core q)
    link = cong (cong R.map) (congFunct M.Draw.core p q)
    direct : cong common (p ∙ q) ≡ S.merid (L.read (J.inl b))
    direct = congFunct common p q ∙ end
    axis : link ∙ reading ≡ direct
    axis = cong (link ∙_) reads-direct ∙ assoc link map-edges end
      ∙ cong (_∙ end) (sym (F.composition M.Draw.core R.map p q))

  north : At.link true ∙ R.reads S.north ≡ At.direct true
  north = At.axis true
  south : At.link false ∙ R.reads S.south ≡ At.direct false
  south = At.axis false
