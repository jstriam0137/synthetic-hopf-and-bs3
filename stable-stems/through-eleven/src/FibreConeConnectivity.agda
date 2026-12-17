{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreConeConnectivity where

-- Blakers–Massey range for recovering a base from its fibre.
-- If the base is (k+2)-connected in the library convention, a
-- sufficiently accurate model of the fibre improves the comparison
-- with the mapping cone by k additional degrees.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; compIso; iso)
open import Cubical.Foundations.Path using (PathP≡Path; isProp→SquareP)
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding→hasPropFibers)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected

private
  module Const {X Y : Type₀} (m n : ℕ) (c : isConnected n X) (h : isOfHLevel (m + n) Y) where
    abstract
      level : (t : X → Y) → isOfHLevel m (Σ[ y ∈ Y ] ((x : X) → t x ≡ y))
      level t = isOfHLevelRetract m
        (λ { (v , e) → (λ (_ : Unit) → v) , sym (funExt e) })
        (λ { (a , p) → a tt , funExt⁻ (sym p) }) (λ _ → refl)
        (isOfHLevelPrecomposeConnected m n (λ _ → Y , h)
          (λ (_ : X) → tt) (isConnected→isConnectedFun n c) t)

module For {A B C : Type₀} (k l : ℕ) (d : B → C) (c : C)
  (r : A → fiber d c) (connected : isConnected (2 + k) C)
  (fibres : isConnectedFun l d) (approx : isConnectedFun (k + l) r) where
  private n = k + l
  σ : A → B
  σ z = fst (r z)
  p : (z : A) → d (σ z) ≡ c
  p z = snd (r z)

  map : P.cofib σ → C
  map (P.inl _) = c
  map (P.inr x) = d x
  map (P.push z i) = p z (~ i)

  private
    module Sections (D : C → TypeOfHLevel ℓ-zero (suc n))
      (s : (x : P.cofib σ) → fst (D (map x))) where

      Y : C → Type₀
      Y y = fst (D y)

      Ext : C → Type₀
      Ext y = Σ[ a ∈ Y y ] ((v : fiber d y) →
        PathP (λ i → Y (snd v i)) (s (P.inr (fst v))) a)

      abstract
        level : (y : C) → isOfHLevel (suc k) (Ext y)
        level y = transport (λ i → isOfHLevel (suc k) (Σ[ a ∈ Y y ] ((v : fiber d y) →
          PathP≡Path (λ j → Y (snd v j)) (s (P.inr (fst v))) a (~ i))))
          (Const.level (suc k) l (fibres y) (snd (D y)) (λ v → subst Y (snd v) (s (P.inr (fst v)))))

      value = s (P.inl tt)

      edge : (v : fiber d c) → TypeOfHLevel ℓ-zero n
      edge v = PathP (λ i → Y (snd v i)) (s (P.inr (fst v))) value ,
        isOfHLevelPathP' n (snd (D c)) _ _

      restrict = elim.isIsoPrecompose r n edge approx

      path : (z : A) → fst (edge (r z))
      path z i = s (P.push z (~ i))

      seed : Ext c
      seed = value , Iso.inv restrict path

      at-point = elim.isIsoPrecompose (λ (_ : Unit) → c) (suc k) (λ y → Ext y , level y)
        (isConnectedPoint (suc k) connected c)

      section : (y : C) → Ext y
      section = Iso.inv at-point (λ _ → seed)

      compare = funExt⁻ (Iso.sec at-point (λ _ → seed)) tt
      out : (y : C) → Y y
      out y = fst (section y)

      AtCone = Σ[ a ∈ Y c ] ((z : A) →
        PathP (λ i → Y (p z i)) (s (P.inr (σ z))) a)
      cone : Ext c → AtCone
      cone (a , f) = a , f ∘ r
      join : cone (section c) ≡ (value , path)
      join = cong cone compare ∙ ΣPathP (refl , Iso.sec restrict path)

      module Boundary (z : A) where
        T : I → Type₀
        T i = singlP (λ t → Y (p z (i ∧ t))) (s (P.inr (σ z)))

        start : PathP T (out (d (σ z)) , snd (section (d (σ z))) (σ z , refl))
          (out c , snd (section c) (r z))
        start i = out (p z i) , snd (section (p z i)) (σ z , λ t → p z (i ∧ t))

        finish : PathP T (s (P.inr (σ z)) , refl) (value , path z)
        finish i = path z i , λ t → path z (i ∧ t)

        first : start i0 ≡ finish i0
        first j = snd (start i0) (~ j) , λ t → snd (start i0) (t ∧ ~ j)
        last : start i1 ≡ finish i1
        last j = fst (join j) , snd (join j) z

        square : SquareP (λ i _ → T i) first last start finish
        square = isProp→SquareP (λ _ _ → isPropSinglP) start finish first last

      law : (x : P.cofib σ) → out (map x) ≡ s x
      law (P.inl _) = cong fst join
      law (P.inr x) = sym (snd (section (d x)) (x , refl))
      law (P.push z i) j = fst (Boundary.square z (~ i) j)

  abstract
    map-connected : isConnectedFun (suc n) map
    map-connected = elim.isConnectedPrecompose map (suc n)
      (λ D → Sections.out D , λ s → funExt (Sections.law D s))
