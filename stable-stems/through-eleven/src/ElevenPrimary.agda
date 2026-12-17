{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenPrimary where

-- Strip off the factors coprime to three while keeping the cubic
-- coordinate fixed. No decidable equality of homotopy classes is used.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ElevenCubic using (A; D; R; H; target; Candidate; bottom; Reduced; reduced)
import RimThree as S
import FiveLow
import ThreeOnThree as LowGroup
import BetaOne as B

module Strip (G : Group₀) (c : Comm G) where
  private
    open GroupStr (snd G) using (1g)
    s = Torsion.scale G c

  clean : GroupHom G G
  clean = compGroupHom (s 64) (s 448)

  abstract
    -- For 672 = 3·224 and 576 = 9·64. The extra factor
    -- of two makes the first remaining multiplier 1 modulo 3.
    strip : (x : fst G) → pos 672 ℤ[ G ]· (pos 576 ℤ[ G ]· x) ≡ 1g →
      pos 27 ℤ[ G ]· fst clean x ≡ 1g
    strip x e =
      cong (pos 27 ℤ[ G ]·_) (multiply G _ 2 224)
      ∙ sym (homPresℤ· (s 2) _ (pos 27))
      ∙ cong (pos 2 ℤ[ G ]·_) (multiply G _ 3 9
        ∙ cong (pos 3 ℤ[ G ]·_) (sym (homPresℤ· (s 224) _ (pos 9)))
        ∙ sym (multiply G _ 3 224)
        ∙ cong (pos 672 ℤ[ G ]·_) (sym (multiply G x 9 64)) ∙ e)
      ∙ rUnitℤ· G (pos 2)

through = compGroupHom S.lift bottom

-- The remaining additive extension datum lives on S³.
Root : Type₀
Root = Σ[ x ∈ Candidate ] Σ[ t ∈ fst LowGroup.Small.group ]
  pos 3 ℤ[ A ]· fst x ≡ fst through (fst t)

private
  module Low = Strip S.D (π'-comm 12 {A = S₊∙ 3})
  module High = Strip A (π'-comm 14 {A = S₊∙ 5})

  project = compGroupHom (Torsion.scale A (π'-comm 14 {A = S₊∙ 5}) 16) High.clean

  abstract
    keep : (n : ℕ) → (x : fst A) → fst H x ≡ target →
      fst H (pos n ℤ[ A ]· x) ≡ pos n ℤ[ D ]· target
    keep n x e = homPresℤ· H x (pos n) ∙ cong (pos n ℤ[ D ]·_) e

    same : (n : ℕ) → (j : ℕ) → 1 · n ≡ 1 + (j · 3) →
      (x : Candidate) → fst H (pos n ℤ[ A ]· fst x) ≡ target
    same n j p (x , e) = keep n x e ∙ sym (GroupStr.·IdR (snd D) _)
      ∙ snd (inverse 3 n 1 j p) D target (B.three 8)

    fixed : (x : Candidate) → fst H (fst project (fst x)) ≡ target
    fixed x = same 448 149 refl (_ , same 64 21 refl (_ , same 16 5 refl x))

    low-element : (u : fst S.D) → pos 3 ℤ[ S.D ]· fst Low.clean u ≡ 1π' 14
    low-element u = LowGroup.period (fst Low.clean u) (Low.strip u (FiveLow.bound u))

    on-low : (u : fst S.D) → fst High.clean (fst through u) ≡ fst through (fst Low.clean u)
    on-low u = cong (pos 448 ℤ[ A ]·_) (sym (homPresℤ· through u (pos 64)))
      ∙ sym (homPresℤ· through (pos 64 ℤ[ S.D ]· u) (pos 448))

    relation : (x : fst A) (v : fst R) (u : fst S.D) →
      fst bottom v ≡ pos 3 ℤ[ A ]· x → fst S.lift u ≡ pos 16 ℤ[ R ]· v →
      pos 3 ℤ[ A ]· fst project x ≡ fst through (fst Low.clean u)
    relation x v u q f =
      sym (homPresℤ· project x (pos 3)) ∙ cong (fst project) (sym q)
      ∙ cong (fst High.clean) (sym (homPresℤ· bottom v (pos 16)) ∙ cong (fst bottom) (sym f))
      ∙ on-low u

    make : (x : fst A) (e : fst H x ≡ target) (v : fst S.D) → pos 3 ℤ[ S.D ]· v ≡ 1π' 14 →
      pos 3 ℤ[ A ]· x ≡ fst through v → Root
    make x e v p q = (x , e) , (v , p) , q

    root : Reduced → T.∥ Root ∥₁
    root ((x , e) , t) = T.rec T.squash₁ (λ { (v , q) →
      T.map (λ { (u , f) → make (fst project x) (fixed (x , e)) (fst Low.clean u)
        (low-element u) (relation x v u q f) }) (S.cover v) }) t

Primary : Type₀
Primary = Σ[ x ∈ Candidate ] pos 9 ℤ[ A ]· fst x ≡ 1π' 16

abstract
  roots : T.∥ Root ∥₁
  roots = T.rec T.squash₁ root reduced

  nine : (r : Root) → pos 9 ℤ[ A ]· fst (fst r) ≡ 1π' 16
  nine (c , (v , p) , q) = multiply A (fst c) 3 3 ∙ cong (pos 3 ℤ[ A ]·_) q
    ∙ sym (homPresℤ· through v (pos 3))
    ∙ cong (fst through) p ∙ IsGroupHom.pres1 (snd through)

  exists : T.∥ Primary ∥₁
  exists = T.map (λ x → fst x , nine x) roots
