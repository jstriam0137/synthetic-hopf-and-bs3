{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenSelection where

-- Write 12ν = 4v with v = 3ν. Use σ(2v) = Wη and the
-- specified reflection contraction of η·2. On the other
-- side vσ already vanishes. The doubled and quadrupled
-- ambiguities disappear after taking 63 times the answer.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module FourfoldMiddleBracket where
  -- For ⟨f,4v,Ek⟩ require f(2v) ≃ w, a chosen contraction of
  -- twice w, and v(Ek) ≃ 0. The left ambiguity is doubled and
  -- the right ambiguity quadrupled.

  private module DyadicMiddleBracket where
    -- For a Toda bracket whose two composites factor through
    -- dyadic multiples, choose a specified class when the projected
    -- indeterminacy vanishes after the corresponding powers of two.

    open import TrackDifference

    private module TrackPowerDifference where
      -- For a loop of spherical maps, k successive squarings make the
      -- resulting difference divisible by 2ᵏ. Only the final map has
      -- to admit a contraction.
      open import Cubical.Foundations.GroupoidLaws using (lUnit; cong₂Funct)
      open import Cubical.Foundations.Path using (Square→compPath)
      open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
      open import Cubical.Homotopy.Connected using (isConnected)
      open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π-comm)
      open import DyadicPowers using (dyadic)
      open import TrackSquareDifference using (motion; module On)

      module AtPower (n : ℕ) (A : Pointed₀) (c : isConnected 3 (typ A)) where
        open On (suc n) A c using (module X; Maps; null; module AtPoint)
        open X.M

        power : ℕ → Maps → Maps
        power zero x = x
        power (suc k) x = power k (∙Π x x)

        contract : (k : ℕ) {x y : Maps} → x ≡ y → null (power k y) → null (power k x)
        contract k p u = motion (cong (power k) p) ＊ u

        private
          abstract
            loop : (k : ℕ) (x : Maps) (u : null (power k x)) (p : x ≡ x) →
              Σ[ z ∈ fst X.G ] AtPoint.read (power k x) u (cong (power k) p) ≡ dyadic X.G k z
            loop zero x u p = AtPoint.read x u p , refl
            loop (suc k) x u p = fst prev ,
              cong M.read (cong₂Funct op p p) ∙ sym (M.add r s)
              ∙ cong (M.read r ·_) (sym (M.commute r s (swap x x)
                (Square→compPath (λ i j → swap (p i) x j))))
              ∙ cong (λ z → z · z) (snd prev)
              where
              op : Maps → Maps → Maps
              op y z = power k (∙Π y z)
              swap : (y z : Maps) → op y z ≡ op z y
              swap y z = cong (power k) (∙Π-comm y z)
              module M = AtPoint (op x x) u
              r s : op x x ≡ op x x
              r = cong (λ y → op y x) p
              s = cong (op x) p
              prev : Σ[ z ∈ fst X.G ] M.read r ≡ dyadic X.G k z
              prev = loop k (∙Π x x) u (cong (λ y → ∙Π y x) p)

            base : (k : ℕ) (x : Maps) (p : x ≡ x) (u : null (power k x)) →
              Σ[ z ∈ fst X.G ] X.measure (contract k refl u) (contract k p u) ≡ dyadic X.G k z
            base k x p u = fst (loop k x u p) ,
              cong (λ z → X.measure z (contract k p u)) (funExt λ a → sym (lUnit (u a)))
                ∙ snd (loop k x u p)

        abstract
          difference : (k : ℕ) {x y : Maps} (p q : x ≡ y) (u : null (power k y)) →
            Σ[ z ∈ fst X.G ] X.measure (contract k p u) (contract k q u) ≡ dyadic X.G k z
          difference k {x} p = J (λ y a → (q : x ≡ y) (u : null (power k y)) →
            Σ[ z ∈ fst X.G ] X.measure (contract k a u) (contract k q u) ≡ dyadic X.G k z) (base k x) p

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
    open import TrackSquareDifference using (motion)
    open TrackPowerDifference using (module AtPower)
    open import DyadicPowers using (dyadic)
    import HigherStems.Toda as Toda
    open IsGroupHom

    private
      abstract
        pointed : {A X : Pointed₀} → isConnected 3 (typ A) → (f : X →∙ A) →
          (s : stop {A} (fst f)) → T.∥ Σ[ p ∈ f ≡ const∙ _ _ ] ((x : typ X) → motion p x ≡ s x) ∥₁
        pointed {A} {X} c f s = Tr.rec T.squash₁ (λ p → T.∣ ΣPathP (funExt s , p) , (λ _ → refl) ∣₁)
          (fst (isConnectedPathP 1 {A = λ i → s (pt X) i ≡ pt A} (isConnectedPath 2 c _ _) (snd f) refl))

    module On {n m : ℕ} {A B : Pointed₀} (a : isConnected 3 (typ A)) (b : isConnected 3 (typ B))
        (f : B →∙ A) (g : S₊∙ (suc (suc n)) →∙ B)
        (h : S₊∙ (suc (suc m)) →∙ S₊∙ (suc (suc n))) (i j : ℕ)
        (x w : S₊∙ (suc (suc n)) →∙ A) (y t : S₊∙ (suc (suc m)) →∙ B)
        (α : f ∘∙ g ≡ AtPower.power n A a i x) (β : g ∘∙ h ≡ AtPower.power m B b j y)
        (s : stop {A} (fst (AtPower.power n A a i w)))
        (u : stop {B} (fst (AtPower.power m B b j t))) where
      module X = At (suc n) A a using (G; Stop; drop; pre)
      module Y = At (suc m) B b using (G; Stop; drop)
      module Z = At (suc m) A a using (G; Stop; add; measure)
      module U = AtPower n A a using (contract; difference)
      module V = AtPower m B b using (contract; difference)
      module Br = Toda.Bracket f g h using (Member)
      pre = X.pre (suc m) (fst h)
      post = fst (π'∘∙Hom (suc (suc m)) f)
      P = x ≡ w
      Q = y ≡ t

      private
        l : P → X.Stop (fst (f ∘∙ g))
        l p = motion α ＊ U.contract i p s
        r : Q → Y.Stop (fst (g ∘∙ h))
        r q = motion β ＊ V.contract j q u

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
          (before : (x : fst X.G) → isInKer clear (pre (dyadic X.G i x)))
          (after : (y : fst Y.G) → isInKer clear (post (dyadic Y.G j y))) where
        private
          module G = GroupStr (snd D)
          module L = Before (suc n) (suc m) A a (fst h) using (measure)
          module R = After (suc m) b a f using (measure)

          abstract
            first : (p q : P) → isInKer clear (Z.measure (left p) (left q))
            first p q =
              let x , e = U.difference i p q s in cong (fst clear) (sym (L.measure (l p) (l q))
                ∙ cong pre (X.drop (motion α) (U.contract i p s) (U.contract i q s) ∙ e)) ∙ before x

            second : (p q : Q) → isInKer clear (Z.measure (right p) (right q))
            second p q =
              let y , e = V.difference j p q u in cong (fst clear) (sym (R.measure (r p) (r q))
                ∙ cong post (Y.drop (motion β) (V.contract j p u) (V.contract j q u) ∙ e)) ∙ after y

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

  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Homotopy.Group.Base using (∙Π; ∙Π-lUnit; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import DoubledCone using (module LevelAt)
  open import TrackDifference using (stop)
  open import TrackSquareDifference using (motion)
  import StageBracketStarts

  module On {n m : ℕ} {A B : Pointed₀} (a : isConnected 3 (typ A)) (b : isConnected 3 (typ B))
      (f : B →∙ A) (v : S₊∙ (suc (suc n)) →∙ B)
      (k : S₊∙ (suc m) →∙ S₊∙ (suc n)) (w : S₊∙ (suc (suc n)) →∙ A)
      (s : stop {A} (fst (∙Π w w))) where
    h = suspMap m k
    d = v ∘∙ LevelAt.two n
    g = d ∘∙ LevelAt.two n
    private
      square : (S₊∙ (suc (suc m)) →∙ B) → (S₊∙ (suc (suc m)) →∙ B)
      square u = ∙Π u u

      α : f ∘∙ g ≡ ∙Π (f ∘∙ d) (f ∘∙ d)
      α = sym (∘∙-assoc f d (LevelAt.two n)) ∙ LevelAt.double n (f ∘∙ d)

      β : g ∘∙ h ≡ square (square (v ∘∙ h))
      β = StageBracketStarts.At.move d k ∙ cong square (StageBracketStarts.At.move v k)

      u : stop {B} (fst (square (square (const∙ _ _))))
      u = motion (cong square (∙Π-lUnit _) ∙ ∙Π-lUnit _)

    open DyadicMiddleBracket.On a b f g h 1 2 (f ∘∙ d) w (v ∘∙ h) (const∙ _ _) α β s u public

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1Π; ∙Π; ∙Π-rUnit)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.ClassicalLow using (module H)
open import SuspendedEtaChain using (η₃)
open import LowProducts using (ν)
open import SuspensionComposition using (iterate; module Post)
open import DyadicScale using (doubles)
open import DoubledCone using (module LevelAt)
open import TrackSquareDifference using (motion)
open import TenthSuspensions using (module Ten)
open import EighteenTenReading using (f; h; scale; before; after)
open import EighteenTenPeriod using (B)
import TenthKernels
import TenthDetection
import NullHopf
import MarkedNullHopf

import EtaDoubleNull
import HigherStems.Toda as Toda
open ST using (∣_∣₂)
open IsGroupHom

g = ν 12 ∘∙ degree 19 12
module Br = Toda.Bracket f g h

private
  W = Ten.J.W.w
  e = H.suspend η₃ 16
  w = W ∘∙ e
  v = ν 12 ∘∙ degree 19 3
  d = v ∘∙ LevelAt.two 18
  j = π'∘∙Hom 26 (ν 12)
  N = π'Gr 19 (S₊∙ 10)
  M = π'Gr 19 (S₊∙ 17)
  L = π'Gr 26 (S₊∙ 17)

  abstract
    contraction : ∙Π w w ≡ 1Π
    contraction = sym (LevelAt.double 18 w)
      ∙ cong (w ∘∙_) (sym (cong (∙Π (idfun∙ (S₊∙ 20))) (∙Π-rUnit (idfun∙ _))))
      ∙ ∘∙-assoc W e (degree 19 2) ∙ cong (W ∘∙_) (EtaDoubleNull.source 16)
      ∙ constantPointed≡ _ (funExt λ _ → snd W)

    first : T.∥ f ∘∙ d ≡ w ∥₁
    first = Iso.fun ST.PathIdTrunc₀Iso
      (cong ∣_∣₂ (sym (∘∙-assoc f v (LevelAt.two 18)) ∙ LevelAt.double 18 (f ∘∙ v))
        ∙ doubles N 1 ∣ f ∘∙ v ∣₂
        ∙ cong (pos 2 ℤ[ N ]·_) (cong ∣_∣₂ (sym (∘∙-assoc f (ν 12) (degree 19 3)))
          ∙ source-degree 19 3 (f ∘∙ ν 12)
          ∙ cong (pos 3 ℤ[ N ]·_) (sym NullHopf.at-ten))
        ∙ sym (multiply N NullHopf.s₁₀ 2 3)
        ∙ TenthDetection.Whitehead.ten ∙ TenthKernels.mark-ten)

    last : T.∥ v ∘∙ h ≡ const∙ _ _ ∥₁
    last = Iso.fun ST.PathIdTrunc₀Iso
      (cong ∣_∣₂ (∘∙-assoc (ν 12) (degree 19 3) h)
        ∙ cong (fst j) (target-degree (σ 10) 3)
        ∙ homPresℤ· j ∣ h ∣₂ (pos 3)
        ∙ cong (pos 3 ℤ[ L ]·_) (sym (Post.natural 21 14 11 (ν 7) 5 ∣ σ 6 ∣₂)
          ∙ cong (fst (iterate 21 11 5)) (NullHopf.other-order MarkedNullHopf.full)
          ∙ pres1 (snd (iterate 21 11 5)))
        ∙ rUnitℤ· L (pos 3))

    middle : ∣ d ∘∙ LevelAt.two 18 ∣₂ ≡ ∣ g ∣₂
    middle = cong ∣_∣₂ (LevelAt.double 18 d) ∙ doubles M 1 ∣ d ∣₂
      ∙ cong (pos 2 ℤ[ M ]·_) (cong ∣_∣₂ (LevelAt.double 18 v) ∙ doubles M 1 ∣ v ∣₂)
      ∙ sym (multiply M ∣ v ∣₂ 2 2) ∙ cong (pos 4 ℤ[ M ]·_) (source-degree 19 3 (ν 12))
      ∙ sym (multiply M ∣ ν 12 ∣₂ 4 3) ∙ sym (source-degree 19 12 (ν 12))

  module J = FourfoldMiddleBracket.On (isConnectedSubtr 3 8 (sphereConnected 10))
    (isConnectedSubtr 3 15 (sphereConnected 17)) f v (σ 10) w (motion contraction)
  module C = J.With scale before after using (Selected; choose)

  abstract
    member : (x : fst B) → J.Br.Member x → Br.Member x
    member x p = T.rec T.squash₁ (λ u →
      subst (λ q → Toda.Bracket.Member f q h x) u p) (Iso.fun ST.PathIdTrunc₀Iso middle)

    choose : C.Selected
    choose = C.choose first last

generator : fst B
generator = fst choose

abstract
  marked : T.∥ Σ[ x ∈ fst B ] Br.Member x × (fst scale x ≡ generator) ∥₁
  marked = T.map (λ { (x , m , p) → x , member x m , p }) (snd choose)
