{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SquareOrder where

-- The Whitehead square in even and odd dimensions, and extension of the fold.
module EvenSquare where

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso; invIso)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; +-suc; isEvenT; 0≡n·sm→0≡n)
  open import Cubical.Data.Int using (ℤ; pos; abs; abs·; abs≡0)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; IsoSphereJoin⁻Pres∙)
  open import Cubical.HITs.Join using (join; inl)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Whitehead using ([_∣_]; [_∣_]-pre)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
  import HopfKernel.WhiteheadSquare as Squares

  private
    -- The sign of the Hopf invariant depends on the sphere chart.
    -- Its absolute value suffices to detect infinite order.
    abstract
      detect : {A : Group₀} (h : GroupHom A ℤGroup) (x : fst A)
        → abs (fst h x) ≡ 2 → (z : ℤ)
        → z ℤ[ A ]· x ≡ GroupStr.1g (snd A) → z ≡ pos 0
      detect h x norm z killed = abs≡0 z (sym (0≡n·sm→0≡n product))
        where
        product : 0 ≡ abs z · 2
        product = cong abs (sym (ℤ·≡· z (fst h x) ∙ sym (homPresℤ· h x z)
          ∙ cong (fst h) killed ∙ IsGroupHom.pres1 (snd h)))
          ∙ abs· z (fst h x) ∙ cong (abs z ·_) norm

  module On (r : ℕ) where
    m = suc r
    n = suc m
    G = π'Gr (m + m) (S₊∙ n)

    square : S₊∙ (suc (m + m)) →∙ S₊∙ n
    square = [_∣_] {n = m} {m = m} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n))

    private
      pre = [_∣_]-pre {n = m} {m = m} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n))
      Chart : ℕ → Type
      Chart t = Iso (S₊ (suc t)) (join (S₊ m) (S₊ m))
      GroupAt : ℕ → Group₀
      GroupAt t = π'Gr t (S₊∙ n)

      -- Reindex the source dimension once, keeping the join chart variable.
      -- This avoids transporting a homotopy class or a Hopf invariant.
      Claim : ℕ → Type
      Claim t = (chart : Chart t) (p : Iso.fun chart (ptSn (suc t)) ≡ inl (ptSn m))
        → (z : ℤ) → z ℤ[ GroupAt t ]· ST.∣ pre ∘∙ (Iso.fun chart , p) ∣₂
          ≡ GroupStr.1g (snd (GroupAt t)) → z ≡ pos 0

      abstract
        by-invariant : isEvenT n → Claim (suc (suc (r + r)))
        by-invariant even chart p = detect (GroupHom-HopfInvariant-π' r)
          ST.∣ W.attaching ∣₂ (W.Even.whitehead-invariant even)
          where module W = Squares.Whitehead r chart p

    infinite : isEvenT n → (z : ℤ)
      → z ℤ[ G ]· ST.∣ square ∣₂ ≡ GroupStr.1g (snd G) → z ≡ pos 0
    infinite even = subst Claim (sym (cong suc (+-suc r r))) (by-invariant even)
      (invIso (IsoSphereJoin m m)) (IsoSphereJoin⁻Pres∙ m m)

module OddSquare where

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Foundations.GroupoidLaws using (rUnit; symDistr)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn
  open import Cubical.HITs.Sn.Multiplication
  open import Cubical.HITs.Join using (join; inl; inr; push; join→; join-commFun)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Whitehead using ([_∣_]; [_∣_]-pre)
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  import StableStems.JoinSwap as Swap
  import StableStems.ReflectionTorsion as Reflection

  -- For odd n ≥ 3 the Whitehead square of the identity on Sⁿ is killed by 2.
  -- The parity hypothesis records the sign of the swap on Sᵈ * Sᵈ, d = n − 1.
  module On (u k : ℕ) (parity : suc (suc u) · suc (suc u) ≡ k + k) where
    d = suc (suc u)
    n = suc d
    G = π'Gr (d + d) (S₊∙ n)

    square : S₊∙ (suc (d + d)) →∙ S₊∙ n
    square = [_∣_] {n = d} {m = d} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n))

    private
      module Orientation = Swap.Orientation.Even u k parity
      SelfJoin = join (S₊ d) (S₊ d)
      reflect-both : SelfJoin → SelfJoin
      reflect-both = join→ invSphere invSphere
      chart = join→Sphere d d
      back = sphere→Join d d
      w = fst ([_∣_]-pre {n = d} {m = d} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n)))

      -- Inverting both factors preserves the label of each suspension loop.
      abstract
        label : (a b : S₊ d) → invSphere a ⌣S invSphere b ≡ a ⌣S b
        label a b = ⌣Sinvₗ a (invSphere b) ∙ cong invSphere (⌣Sinvᵣ a b)
          ∙ invSphere² (d + d) (a ⌣S b)

        unchanged : (z : SelfJoin) → chart (reflect-both z) ≡ chart z
        unchanged (inl a) = refl
        unchanged (inr b) = refl
        unchanged (push a b i) j = cong σS (label a b) j i

        cancel : (z : SelfJoin) → z ≡ reflect-both z
        cancel z = sym (Iso.ret (IsoSphereJoin d d) z)
          ∙ cong back (sym (unchanged z)) ∙ Iso.ret (IsoSphereJoin d d) (reflect-both z)

      -- The swap reverses the joining path. Inverting its two labels
      -- compensates for this reversal in the Whitehead attaching map.
      loop : (a : S₊ d) → ptSn n ≡ ptSn n
      loop a = σS a ∙ refl

      abstract
        reverse : (a : S₊ d) → sym (loop (invSphere a)) ≡ loop a
        reverse a = cong sym (sym (rUnit _) ∙ σ-invSphere (suc u) a) ∙ rUnit _

        invariant : (z : SelfJoin) → w (reflect-both (join-commFun z)) ≡ w z
        invariant (inl a) = refl
        invariant (inr b) = refl
        invariant (push a b i) j =
          (symDistr (loop (invSphere a)) (loop (invSphere b))
            ∙ cong₂ _∙_ (reverse b) (reverse a)) j i

        fixed : fst square ∘ invSphere' ≡ fst square
        fixed = funExt λ x → cong w (Orientation.inverse-swap x ∙ cancel (join-commFun (back x)))
          ∙ invariant (back x)

    twice : pos 2 ℤ[ G ]· ST.∣ square ∣₂ ≡ GroupStr.1g (snd G)
    twice = Reflection.On.twice (suc u + d) u square fixed

module FoldExtension where

  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Pushout using (Pushout; inl; inr; push)
  open import Cubical.HITs.Join using (join)
  open import Cubical.HITs.Wedge using (_⋁_; ⋁↪; fold⋁; _∨→_; id∨→∙id)
  open import Cubical.HITs.Susp using (Susp∙)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Whitehead
    using ([_∣_]; []comp≡[]; joinTo⋁; Iso-Susp×Susp-cofibJoinTo⋁; Susp×Susp→cofibW≡)
  open import Cubical.Homotopy.HSpace using (HSpace; HSp)
  open import Cubical.Homotopy.Group.Base using (π'Gr; 1Π)
  open import Cubical.Algebra.Group.Base using (GroupStr)

  -- A nullhomotopy of the folded attaching map extends the fold across
  -- the product. The wedge gluing path gives coherence of the two units.
  private
    module Fold (A∙@(A , a) : Pointed₀) where
      X = Susp∙ A
      W : join A A → X ⋁ X
      W = joinTo⋁ {A = A∙} {B = A∙}

      C = Pushout W (λ _ → tt)
      Prod = typ X × typ X

      lift-fold : (chart : Iso Prod C)
        → ((w : X ⋁ X) → Iso.inv chart (inl w) ≡ ⋁↪ w)
        → ((z : join A A) → fold⋁ (W z) ≡ pt X) → HSpace X
      lift-fold chart on-wedge null = HSp (λ x y → multiply (x , y))
        (λ x → restrict (inr x)) (λ x → restrict (inl x))
        (λ i → restrict (push tt (~ i)))
        where
        cone : C → typ X
        cone (inl w) = fold⋁ w
        cone (inr _) = pt X
        cone (push z i) = null z i

        multiply : Prod → typ X
        multiply = λ p → cone (Iso.fun chart p)

        restrict : (w : X ⋁ X) → multiply (⋁↪ w) ≡ fold⋁ w
        restrict w = cong multiply (sym (on-wedge w))
          ∙ cong cone (Iso.sec chart (inl w))

      from-null : ((z : join A A) → fold⋁ (W z) ≡ pt X) → HSpace X
      from-null = lift-fold (Iso-Susp×Susp-cofibJoinTo⋁ A A a a)
        (funExt⁻ (Susp×Susp→cofibW≡ A A a a))

  module On (r : ℕ) where
    m = suc r
    n = suc m
    G = π'Gr (m + m) (S₊∙ n)
    square : S₊∙ (suc (m + m)) →∙ S₊∙ n
    square = [_∣_] {n = m} {m = m} (idfun∙ (S₊∙ n)) (idfun∙ (S₊∙ n))

    private
      module F = Fold (S₊∙ m)
      identity = idfun∙ (S₊∙ n)
      chart = IsoSphereJoin m m

      -- Cubical's Whitehead product is the attaching map followed by
      -- the wedge of its arguments. For two identities this is the fold.
      folded : (x : S₊ (suc (m + m))) →
        fold⋁ (F.W (Iso.inv chart x)) ≡ fst square x
      folded x = cong (λ f → f (F.W (Iso.inv chart x)))
        (sym (cong fst (id∨→∙id {A = S₊∙ n}))
         ∙ sym (cong₂ _∨→_ (∘∙-idˡ identity) (∘∙-idˡ identity)))
        ∙ cong (λ f → fst f x) ([]comp≡[] {n = m} {m = m} identity identity)

      from-path : square ≡ 1Π {A = S₊∙ n} {n = suc (m + m)} → HSpace (S₊∙ n)
      from-path p = F.from-null λ z →
        cong (λ w → fold⋁ (F.W w)) (sym (Iso.ret chart z))
        ∙ folded (Iso.fun chart z) ∙ cong (λ f → fst f (Iso.fun chart z)) p

    extend : ST.∣ square ∣₂ ≡ GroupStr.1g (snd G) → PT.∥ HSpace (S₊∙ n) ∥₁
    extend p = PT.map from-path (Iso.fun ST.PathIdTrunc₀Iso p)


open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true; false≢true)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; isOdd)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-suc; ·-distribʳ; isEvenT; evenOrOdd)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·-negsuc)

private
  -- An odd multiple of an element killed by two detects its vanishing.
  module TwoTorsion (A : Group₀) (x : fst A)
    (twice : pos 2 ℤ[ A ]· x ≡ GroupStr.1g (snd A)) where
    open GroupStr (snd A) renaming (_·_ to _⋆_)

    double : x ⋆ x ≡ 1g
    double = cong (x ⋆_) (sym (·IdR x)) ∙ twice

    positive : (k : ℕ) → isOdd (pos k) ≡ true → pos k ℤ[ A ]· x ≡ x
    positive zero p = Empty.rec (false≢true p)
    positive (suc zero) p = ·IdR x
    positive (suc (suc k)) p =
      ·Assoc x x y ∙ cong (_⋆ y) double ∙ ·IdL y ∙ positive k p
      where y = pos k ℤ[ A ]· x

    detect : (z : ℤ) → isOdd z ≡ true → z ℤ[ A ]· x ≡ 1g → x ≡ 1g
    detect (pos k) p killed = sym (positive k p) ∙ killed
    detect (negsuc k) p killed = sym (·IdR x)
      ∙ cong (x ⋆_) (sym killed ∙ ℤ·-negsuc A k x ∙ cong inv (positive (suc k) p))
      ∙ ·InvR x

  half : (d : ℕ) → isEvenT d → Σ[ k ∈ ℕ ] d ≡ k + k
  half zero _ = 0 , refl
  half (suc zero) p = Empty.rec p
  half (suc (suc d)) p with half d p
  ... | k , e = suc k , cong suc (cong suc e ∙ sym (+-suc k k))

  -- In odd sphere dimension the join factors have even dimension d,
  -- so the exponent d² controlling their interchange is even.
  square-even : (d : ℕ) → isEvenT d → Σ[ k ∈ ℕ ] d · d ≡ k + k
  square-even d p with half d p
  ... | k , e = k · d , cong (_· d) e ∙ sym (·-distribʳ k k d)

  twice-zero : (r : ℕ) → isEvenT (suc r) →
    pos 2 ℤ[ FoldExtension.On.G r ]· ST.∣ FoldExtension.On.square r ∣₂
      ≡ GroupStr.1g (snd (FoldExtension.On.G r))
  twice-zero zero p = Empty.rec p
  twice-zero (suc u) p with square-even (suc (suc u)) p
  ... | k , parity = OddSquare.On.twice u k parity

module On (r : ℕ) where
  open FoldExtension.On r public using (m; n; G; square)

  -- In even dimension the Hopf invariant rules out odd annihilators.
  -- In odd dimension the square is killed by two, hence already zero.
  inhabit : (z : ℤ) → isOdd z ≡ true
    → z ℤ[ G ]· ST.∣ square ∣₂ ≡ GroupStr.1g (snd G)
    → PT.∥ HSpace (S₊∙ n) ∥₁
  inhabit z p killed with evenOrOdd n
  ... | inl even = Empty.rec (false≢true
    (sym (cong isOdd (EvenSquare.On.infinite r even z killed)) ∙ p))
  ... | inr odd = FoldExtension.On.extend r
    (TwoTorsion.detect G ST.∣ square ∣₂ (twice-zero r odd) z p killed)
