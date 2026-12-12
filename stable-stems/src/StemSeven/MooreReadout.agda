{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreReadout where

-- Reading a filtration in ΩS³. Multiplication by 1280 is invertible
-- on the 27- and 9-torsion groups, so a three-label bound on this
-- image already controls both torsion groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.FiniteFamilyBound
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (EtaOnto)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.SphereAction using (module Read)
open import StemSeven.FromThree using (S)
open import StemSeven.SixOdd using (module Low)
open import StemSeven.MooreTower using (Tower; module From)
open import StemSeven.MooreColumns using (Third)
import StemSeven.TorsionTransfer as TT

Readout : (t : Tower) → Type₀
Readout t = Σ[ u ∈ (typ (Tower.C t) → L) ] ((x : fst S) →
  T.∥ Σ[ y ∈ (S₊ 9 → typ (Tower.C t)) ]
    Sphere.value 8 (u ∘ y) ≡ pos 4 ℤ[ S ]· x ∥₁)

Image : Type₀
Image = ImageBound 3 (pos 1280 ℤ[ S ]·_)

private
  module Using (t : Tower) (r : Readout t) where
    C = Tower.C t
    G = π'Gr 8 C
    u = fst r
    module U = Read.Along 8 C u

    abstract
      reach : (x : fst S) → T.∥ Σ[ z ∈ fst G ] fst U.read z ≡ pos 4 ℤ[ S ]· x ∥₁
      reach x = T.rec T.squash₁ (λ { (y , p) → Tr.rec T.squash₁
        (λ e → T.∣ ST.∣ (y , e) ∣₂ , sym (U.natural (y , e)) ∙ p ∣₁)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 4 (From.connected t))
          (y (ptSn 9)) (pt C))) }) (snd r x)

      image : (q : Map) (s : Chart q) → EtaOnto → Third → Image
      image q s e b = image-via (pos 1280 ℤ[ S ]·_)
        (fst U.read ∘ (pos 320 ℤ[ G ]·_))
        (λ x → T.map (λ { (z , p) → z , homPresℤ· U.read z (pos 320)
          ∙ cong (pos 320 ℤ[ S ]·_) p ∙ sym (multiply S x 320 4) }) (reach x))
        (image-postcompose (pos 320 ℤ[ G ]·_) (fst U.read) (From.bound t q s e b))

TowerTest : Type₁
TowerTest = T.∥ Σ[ t ∈ Tower ] Readout t ∥₁

abstract
  image : (q : Map) (s : Chart q) → EtaOnto → Third → TowerTest → Image
  image q s e b = T.rec (isPropImageBound 3 (pos 1280 ℤ[ S ]·_))
    (λ { (t , r) → Using.image t r q s e b })

  bound : (d : ℕ) → TT.Inverse d 1280 → Image → Bound 3 (fst (Low.group d))
  bound d inv im l f = T.map (λ { (label , test) → label , λ i j p →
    kerGroup≡ (Low.scale d)
      (sym (snd inv S (fst (f i)) (snd (f i)))
       ∙ cong (pos (fst inv) ℤ[ S ]·_) (test i j p)
       ∙ snd inv S (fst (f j)) (snd (f j))) }) (im l (fst ∘ f))

  nine : Image → Bound 3 (fst (Low.group 9))
  nine = bound 9 (TT.inverse 9 1280 5 711 refl)

  twenty-seven : Image → Bound 3 (fst (Low.group 27))
  twenty-seven = bound 27 (TT.inverse 27 1280 5 237 refl)
