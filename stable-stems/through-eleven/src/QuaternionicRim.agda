{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicRim where

private
  module FibreConeRange where
    -- A high-connectivity approximation to a single fibre suffices to
    -- reconstruct the base, through the next dimension, as a mapping cone.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.Equiv using (fiber)
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; compIso; iso)
    open import Cubical.Foundations.Path using (PathP≡Path; isProp→SquareP)
    open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding→hasPropFibers)
    open import Cubical.Data.Nat.Base using (ℕ; suc)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.Data.Sigma using (ΣPathP)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.Truncation as T
    open import Cubical.Homotopy.Connected

    private
      module Const {X Y : Type₀} (n : ℕ) (c : isConnected n X) (h : isOfHLevel (suc n) Y) where
        k : Y → X → Y
        k y _ = y

        embedding : isEmbedding k
        embedding a b = isoToIsEquiv (compIso (iso (λ p _ → p) (λ f → f tt)
          (λ _ → refl) (λ _ → refl)) (compIso
            (elim.isIsoPrecompose (λ (_ : X) → tt) n
              (λ _ → (a ≡ b) , isOfHLevelPath' n h a b) (isConnected→isConnectedFun n c))
            (iso funExt funExt⁻ (λ _ → refl) (λ _ → refl))))

        abstract
          prop : (t : X → Y) → isProp (Σ[ y ∈ Y ] ((x : X) → t x ≡ y))
          prop t = isOfHLevelRetractFromIso 1
            (iso (λ { (y , p) → y , sym (funExt p) })
              (λ { (y , p) → y , funExt⁻ (sym p) }) (λ _ → refl) (λ _ → refl))
            (isEmbedding→hasPropFibers embedding t)

    module For {A B C : Type₀} (n : ℕ) (d : B → C) (c : C)
      (r : A → fiber d c) (connected : isConnected 2 C)
      (fibres : isConnectedFun n d) (approx : isConnectedFun n r) where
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
            prop : (y : C) → isProp (Ext y)
            prop y = transport (λ i → isProp (Σ[ a ∈ Y y ] ((v : fiber d y) →
              PathP≡Path (λ j → Y (snd v j)) (s (P.inr (fst v))) a (~ i))))
              (Const.prop n (fibres y) (snd (D y)) (λ v → subst Y (snd v) (s (P.inr (fst v)))))

          value = s (P.inl tt)

          edge : (v : fiber d c) → TypeOfHLevel ℓ-zero n
          edge v = PathP (λ i → Y (snd v i)) (s (P.inr (fst v))) value ,
            isOfHLevelPathP' n (snd (D c)) _ _

          restrict = elim.isIsoPrecompose r n edge approx

          path : (z : A) → fst (edge (r z))
          path z i = s (P.push z (~ i))

          seed : Ext c
          seed = value , Iso.inv restrict path

          section : (y : C) → Ext y
          section y = T.rec (prop y) (λ u → subst Ext u seed) (fst (isConnectedPath 1 connected c y))

          compare = prop c (section c) seed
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

-- Lift the looped Whitehead square to the two axes. Its mapping cone
-- models the next James stage after looping, through dimension seven.
open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import HopfInvariantOne.Geometry.RelativeLoopShift using
  (loop-fiber-equivalence; fiber-inclusion; loop-fiber-projection)
open import HopfInvariantOne.Geometry.FiberBaseChangeConnectivity using (module BaseChange)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import QuaternionicAxes

shift = loop-fiber-equivalence 1 M.bottom
rim : S₊∙ 6 →∙ fiber∙ b
rim = ≃∙map shift ∘∙ (Ω→ M.rim ∘∙ toSuspPointed (S₊∙ 6))

w : S₊∙ 6 →∙ X
w = fiber-inclusion b ∘∙ rim

Lift = Σ[ σ ∈ (S₊∙ 6 →∙ B) ] u ∘∙ σ ≡ w

abstract
  rim-connected : isConnectedFun 9 (fst rim)
  rim-connected = isConnectedComp _ _ 9 (isEquiv→isConnected _ (snd (fst shift)) 9)
    (isConnectedComp _ _ 9 (isConnectedΩ→ 9 M.rim M.rim-connected)
      (isConnectedFunSubtr 9 3 _ (isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6))))

  exists : T.∥ Lift ∥₁
  exists = T.rec T.squash₁ (λ { (v , p) → choose v p })
    (post-surjective 5 u (isConnectedFunSubtr 7 2 _ u-connected) ST.∣ w ∣₂)
    where
    open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom)
    choose : (v : π' 6 B) → fst (π'∘∙Hom 5 u) v ≡ ST.∣ w ∣₂ → T.∥ Lift ∥₁
    choose = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt (λ _ → T.squash₁ _ _)))
      (λ a e → T.map (a ,_) (Iso.fun ST.PathIdTrunc₀Iso e))

module At (v : Lift) where
  σ = fst v

  private
    module F = BaseChange (fst u) (fst b)
    lift-rim : S₊ 6 → fiber (fst d) (pt Y)
    lift-rim z = fst σ z , cong (fst b) (λ i → fst (snd v i) z) ∙ snd (fst rim z)

    abstract
      triangle : F.on-fiber (pt Y) ∘ lift-rim ≡ fst rim
      triangle i z = fst (snd v i) z ,
        compPath-filler' (cong (fst b) (λ j → fst (snd v j) z)) (snd (fst rim z)) (~ i)

      connected : isConnectedFun 7 lift-rim
      connected = isConnectedFunCancel' lift-rim (F.on-fiber (pt Y)) 7
        (F.fiber-connected 8 (isConnectedFunSubtr 8 1 _ u-connected) _)
        (subst (isConnectedFun 7) (sym triangle) (isConnectedFunSubtr 7 2 _ rim-connected))

  abstract
    null : d ∘∙ σ ≡ const∙ _ _
    null = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z → snd (lift-rim z))

  module Cone = FibreConeRange.For 7 (fst d) (pt Y) lift-rim
    (isConnectedSubtr 2 2 y-connected) d-connected connected

  open Cone public using (map; map-connected)
