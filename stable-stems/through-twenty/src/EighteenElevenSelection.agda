{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenSelection where

-- Put v = 3ν₁₈. The relation σ₁₁v = W₁₁ transfers the
-- reflection contraction to the first face of ⟨σ,2v,σ⟩.
-- The two remaining homotopies have only doubled ambiguity.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module DoubleMiddleBracket where
  -- With an actual contraction of twice fv, the two choices for
  -- ⟨f,2v,Eh⟩ vary only by doubles. Thus we can read a single
  -- element whenever the doubled indeterminacy disappears.
  open import Cubical.Foundations.HLevels using (isSetΣ)
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (_×_; ΣPathP; Σ≡Prop)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.Truncation as Tr
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP)
  open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π-lUnit; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import DoubledCone using (module LevelAt)
  open import TrackDifference
  open import TrackSquareDifference using (motion; module Double)
  import StageBracketStarts
  import HigherStems.Toda as Toda
  open IsGroupHom

  private
    abstract
      pointed : {A X : Pointed₀} → isConnected 3 (typ A) → (f : X →∙ A) →
        (s : stop {A} (fst f)) → T.∥ Σ[ p ∈ f ≡ const∙ _ _ ] ((x : typ X) → motion p x ≡ s x) ∥₁
      pointed {A} {X} c f s = Tr.rec T.squash₁ (λ p → T.∣ ΣPathP (funExt s , p) , (λ _ → refl) ∣₁)
        (fst (isConnectedPathP 1 {A = λ i → s (pt X) i ≡ pt A} (isConnectedPath 2 c _ _) (snd f) refl))

  module On {n m : ℕ} {A B : Pointed₀} (a : isConnected 3 (typ A)) (b : isConnected 3 (typ B))
      (f : B →∙ A) (v : S₊∙ (suc (suc n)) →∙ B)
      (k : S₊∙ (suc m) →∙ S₊∙ (suc n)) (w : S₊∙ (suc (suc n)) →∙ A)
      (s : stop {A} (fst (∙Π w w))) where
    h = suspMap m k
    g = v ∘∙ LevelAt.two n
    module X = At (suc n) A a using (module M; G; Stop; drop; pre)
    module Y = At (suc m) B b using (module M; G; S; Stop; drop)
    module Z = At (suc m) A a using (G; Stop; add; measure)
    module U = Double n A a using (contract; even)
    module V = Double m B b using (contract; even)
    module Br = Toda.Bracket f g h using (Member)
    pre = X.pre (suc m) (fst h)
    post = fst (π'∘∙Hom (suc (suc m)) f)
    P = f ∘∙ v ≡ w
    Q = v ∘∙ h ≡ const∙ _ _

    private
      α : f ∘∙ g ≡ ∙Π (f ∘∙ v) (f ∘∙ v)
      α = sym (∘∙-assoc f v (LevelAt.two n)) ∙ LevelAt.double n (f ∘∙ v)

      β : g ∘∙ h ≡ ∙Π (v ∘∙ h) (v ∘∙ h)
      β = StageBracketStarts.At.move v k

      u : Y.Stop (fst (∙Π (const∙ Y.S B) (const∙ Y.S B)))
      u = motion (∙Π-lUnit _)
      l : P → X.Stop (fst (f ∘∙ g))
      l p = motion α ＊ U.contract p s
      r : Q → Y.Stop (fst (g ∘∙ h))
      r q = motion β ＊ V.contract q u

      left : P → Z.Stop (fst ((f ∘∙ g) ∘∙ h))
      left p = l p ▷ᵗ fst h
      right : Q → Z.Stop (fst ((f ∘∙ g) ∘∙ h))
      right q = push f (r q)
      value : P → Q → fst Z.G
      value p q = Z.measure (left p) (right q)

      abstract
        member : (p : P) (q : Q) → Br.Member (value p q)
        member p q = T.map2 (λ { (t , u') (w' , v') → (t , w') , cong ∣_∣₂ (ΣPathP (funExt
          (λ { north → refl ; south → refl ; (merid x i) → λ j →
            (sym (u' (fst h x) j) ∙ cong (fst f) (v' x j) ∙ snd f) i }) , refl)) })
          (pointed a (f ∘∙ g) (l p)) (pointed b (g ∘∙ h) (r q))

    module With {D : Group₀} (clear : GroupHom Z.G D)
        (before : (x : fst X.G) → isInKer clear (pre (X.M._·_ x x)))
        (after : (y : fst Y.G) → isInKer clear (post (Y.M._·_ y y))) where
      private
        module G = GroupStr (snd D)
        module L = Before (suc n) (suc m) A a (fst h) using (measure)
        module R = After (suc m) b a f using (measure)

        abstract
          first : (p q : P) → isInKer clear (Z.measure (left p) (left q))
          first p q =
            let x , e = U.even p q s in cong (fst clear) (sym (L.measure (l p) (l q))
              ∙ cong pre (X.drop (motion α) (U.contract p s) (U.contract q s) ∙ e)) ∙ before x

          second : (p q : Q) → isInKer clear (Z.measure (right p) (right q))
          second p q =
            let y , e = V.even p q u in cong (fst clear) (sym (R.measure (r p) (r q))
              ∙ cong post (Y.drop (motion β) (V.contract p u) (V.contract q u) ∙ e)) ∙ after y

          same : (p p' : P) (q q' : Q) → fst clear (value p q) ≡ fst clear (value p' q')
          same p p' q q' = cong (fst clear) (sym (Z.add (left p) (left p') (right q)))
            ∙ pres· (snd clear) (Z.measure (left p) (left p')) (value p' q)
            ∙ cong (G._· fst clear (value p' q)) (first p p') ∙ G.·IdL _
            ∙ sym (G.·IdR _) ∙ cong (fst clear (value p' q) G.·_) (sym (second q q'))
            ∙ sym (pres· (snd clear) (value p' q) (Z.measure (right q) (right q')))
            ∙ cong (fst clear) (Z.add (left p') (right q) (right q'))

      Selected : Type
      Selected = Σ[ z ∈ fst D ] T.∥ Σ[ x ∈ fst Z.G ] Br.Member x × (fst clear x ≡ z) ∥₁

      abstract
        choose : T.∥ P ∥₁ → T.∥ Q ∥₁ → Selected
        choose p q = T.rec→Set (isSetΣ G.is-set (λ _ → isProp→isSet T.squash₁))
          (λ { (r , s') → fst clear (value r s') , T.∣ value r s' , member r s' , refl ∣₁ })
          (λ { (r , s') (t , u') → Σ≡Prop (λ _ → T.squash₁) (same r t s' u') })
          (T.map2 _,_ p q)

private module OddWhiteheadDouble where
  -- For an odd-dimensional sphere, swapping the two factors gives
  -- a selected homotopy class of nullhomotopies of twice the square.

  import Cubical.HITs.SetTruncation as ST

  private module SeventeenSquareTrack where
    -- At S¹⁷ the interchange gives a free homotopy. Its component as
    -- a based homotopy is canonical since the target is 2-connected.
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (suspFun∙)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base using (-Π; ∙Π; 1Π; ∙Π-rCancel)
    open import SuspensionComposition using (S; raise; module Along)
    open import JoinInterchange using (normalize-many)
    import SphereJoinRow
    import OddSquareTrack as T

    abstract
      based : {X Y : Pointed₀} → isConnected 4 (typ Y) →
        (f g : X →∙ Y) → fst f ≡ fst g → ST.∥ f ≡ g ∥₂
      based {X} {Y} c f g p = Tr.rec {n = 2} ST.squash₂
        (λ q → ST.∣ ΣPathP (p , q) ∣₂)
        (fst (isConnectedPathP 2 {A = λ i → p i (pt X) ≡ pt Y}
          (isConnectedPath 3 c _ _) (snd f) (snd g)))

    module At (f : S₊∙ 15 →∙ S₊∙ 8) where
      private
        u = fst (Along.ordinary 14 7 8 f)
        v = fst (Along.ordinary 14 7 15 f)
        module M = T.Square 14 7 f refl v u refl refl
        sq = suspFun∙ M.x
        abstract
          negative : ST.∥ sq ≡ -Π sq ∥₂
          negative = based (isConnectedSubtr 4 14 (sphereConnected 17)) sq (-Π sq)
            (M.odd 264 refl refl ∙ sym (funExt (SphereJoinRow.negative 29 15 (M.x , refl))))

          align : sq ≡ raise 14 7 9 f ∘∙ raise 14 7 16 f
          align = T.compose u v ∙ cong₂ _∘∙_ (normalize-many 14 7 9 f) (normalize-many 14 7 16 f)

      abstract
        twice : (x : S₊∙ 24 →∙ S₊∙ 17) (y : S₊∙ 31 →∙ S₊∙ 24) →
          x ≡ raise 14 7 9 f → y ≡ raise 14 7 16 f →
          ST.∥ ∙Π (x ∘∙ y) (x ∘∙ y) ≡ 1Π ∥₂
        twice x y e d = ST.map (λ p → cong (∙Π (x ∘∙ y))
          (sym r ∙ p ∙ cong -Π r) ∙ ∙Π-rCancel (x ∘∙ y)) negative
          where
          r : sq ≡ x ∘∙ y
          r = align ∙ cong₂ _∘∙_ (sym e) (sym d)

  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
  open import Cubical.HITs.Sn using (invSphere'; sphereConnected)
  open import Cubical.HITs.Susp using (north; south; merid)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr')
  open import Cubical.Homotopy.Group.Base using (-Π; ∙Π; ∙Π-lCancel; 1Π)
  open SeventeenSquareTrack using (based)
  import OddWhiteheadReflection

  module On (u k : ℕ) (parity : suc (suc u) · suc (suc u) ≡ k + k) where
    open OddWhiteheadReflection.On u k parity
    private
      abstract
        inverse-map : fst (-Π square) ≡ fst square ∘ invSphere'
        inverse-map = funExt λ { north → refl ; south → refl ; (merid a i) → refl }

    abstract
      contraction : ST.∥ ∙Π square square ≡ 1Π ∥₂
      contraction = ST.map (λ p → cong (λ z → ∙Π z square) (sym p) ∙ ∙Π-lCancel square)
        (based (isConnectedSubtr' u 4 (sphereConnected n)) (-Π square) square (inverse-map ∙ fixed))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; 1Π; ∙Π)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (ν)
open import SuspensionComposition using (iterate; module Post)
open import DyadicScale using (doubles)
open import DoubledCone using (module LevelAt)
open import TrackSquareDifference using (motion)
open import EighteenElevenShuffle using (f; g; h; module Q; module A)
open import EighteenElevenReading using (module Test; before-twice; after-twice)
open import EighteenElevenEight using (Long; prop; detects)
import HigherStems.Toda as Toda
import TenthDetection
import NullHopf
import MarkedNullHopf
import OddWhiteheadReflection

open ST using (∣_∣₂)
open IsGroupHom

private
  module W = OddWhiteheadReflection.On 8 50 refl using (square)
  v = ν 13 ∘∙ degree 20 3
  d = v ∘∙ LevelAt.two 19
  j = π'∘∙Hom 27 (ν 13)
  M = π'Gr 20 (S₊∙ 18)
  L = π'Gr 27 (S₊∙ 18)
  module B = Toda.Bracket f d h using (Member)

  abstract
    first : T.∥ f ∘∙ v ≡ W.square ∥₁
    first = Iso.fun ST.PathIdTrunc₀Iso
      (cong ∣_∣₂ (sym (∘∙-assoc f (ν 13) (degree 20 3)))
        ∙ source-degree 20 3 (f ∘∙ ν 13)
        ∙ cong (pos 3 ℤ[ π'Gr 20 (S₊∙ 11) ]·_) (sym NullHopf.at-eleven)
        ∙ TenthDetection.Whitehead.eleven)

    last : T.∥ v ∘∙ h ≡ const∙ _ _ ∥₁
    last = Iso.fun ST.PathIdTrunc₀Iso
      (cong ∣_∣₂ (∘∙-assoc (ν 13) (degree 20 3) h)
        ∙ cong (fst j) (target-degree (σ 11) 3)
        ∙ homPresℤ· j ∣ h ∣₂ (pos 3)
        ∙ cong (pos 3 ℤ[ L ]·_) (sym (Post.natural 21 14 11 (ν 7) 6 ∣ σ 6 ∣₂)
          ∙ cong (fst (iterate 21 11 6)) (NullHopf.other-order MarkedNullHopf.full)
          ∙ pres1 (snd (iterate 21 11 6)))
        ∙ rUnitℤ· L (pos 3))

    middle : ∣ d ∣₂ ≡ ∣ g ∣₂
    middle = cong ∣_∣₂ (LevelAt.double 19 v) ∙ doubles M 1 ∣ v ∣₂
      ∙ cong (pos 2 ℤ[ M ]·_) (source-degree 20 3 (ν 13))
      ∙ sym (multiply M ∣ ν 13 ∣₂ 2 3) ∙ sym (source-degree 20 6 (ν 13))

    member : (x : fst Q.G) → B.Member x → A.Member x
    member x p = T.rec T.squash₁ (λ e →
      subst (λ u → Toda.Bracket.Member f u h x) e p) (Iso.fun ST.PathIdTrunc₀Iso middle)

  Chosen = Σ[ z ∈ fst Q.G ] T.∥ Σ[ x ∈ fst Q.G ] B.Member x × (fst Test.scale x ≡ z) ∥₁

  module At (t : ∙Π W.square W.square ≡ 1Π) where
    module J = DoubleMiddleBracket.On (isConnectedSubtr 3 9 (sphereConnected 11))
      (isConnectedSubtr 3 16 (sphereConnected 18)) f v (σ 11) W.square (motion t) using (module With)
    module C = J.With Test.scale before-twice after-twice using (choose)
    choice : Chosen
    choice = C.choose first last

  abstract
    choose : Chosen
    choose = ST.rec (isSetΣ ST.squash₂ (λ _ → isProp→isSet T.squash₁))
      At.choice (OddWhiteheadDouble.On.contraction 8 50 refl)

generator : fst Q.G
generator = fst choose

abstract
  marked : T.∥ Σ[ x ∈ fst Q.G ] A.Member x × (fst Test.scale x ≡ generator) ∥₁
  marked = T.map (λ { (x , m , p) → x , member x m , p }) (snd choose)

  long : Long generator
  long = T.rec (prop _) (λ { (x , m , p) → subst Long p (detects x m) }) marked
