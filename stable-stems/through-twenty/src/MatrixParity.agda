{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MatrixParity where

-- Compare the two brackets on the nine-sphere using a low matrix
-- with vanishing second James invariant. Since one bracket is odd,
-- the other is odd too.

open import Cubical.Foundations.Prelude

private module FifthMatrixParity where
  -- The parity test works for *any fixed* James map agreeing on J₂.
  -- Compare its nonzero value with the two possibilities in 3·C₆.
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (Period)
  open import EleventhDescent using (A)
  open import FiveFibre using (James; Agreement)
  open import BinaryJamesFour using (H)
  open import ElevenResidue using (C; on-five; exact-five)
  import ElevenJamesResidue as R
  import FourthJamesLive
  open IsGroupHom

  private
    module X = GroupStr (snd A)
    module Z = GroupStr (snd C)
    module V = GroupStr (snd (π'Gr 15 (S₊∙ 9)))
    f = compGroupHom on-five (Torsion.scale C +ₘ-comm 3)

    abstract
      parity : (i : Fin 6) → Period 3 C i ⊎ (pos 3 ℤ[ C ]· i ≡ (3 , tt))
      parity (0 , _) = inl refl
      parity (1 , _) = inr refl
      parity (2 , _) = inl refl
      parity (3 , _) = inr refl
      parity (4 , _) = inl refl
      parity (5 , _) = inr refl
      parity (6 , ())

      even : (x : fst A) → isInKer f x → Period 252 A x
      even x p = multiply A x 84 3 ∙ exact-five _ (homPresℤ· on-five x (pos 3) ∙ p)

      difference : (x y : fst A) → fst f x ≡ fst f y → Period 252 A (y X.· X.inv x)
      difference x y e = even _ (pres· (snd f) y (X.inv x)
        ∙ cong₂ Z._·_ (sym e) (presinv (snd f) x) ∙ Z.·InvR _)

  module At (h : James) (a : Agreement h) where
    private
      module J = FourthJamesLive.On h a using (live)
      g = compGroupHom (Torsion.scale A (π'-comm 14 {A = S₊∙ 5}) 63) (H h)

      abstract
        odd : (y : fst A) → ¬ isInKer g y → fst f y ≡ (3 , tt)
        odd y n = Sum.rec (λ p → Empty.rec
          (transport (R.quadratic y) T.∣ h , a , n ∣₁ (even y p))) (λ p → p)
          (parity (fst on-five y))

    abstract
      period : (x : fst A) → isInKer (H h) x → Period 252 A x
      period x p = Sum.rec (even x) (λ q → T.rec (ST.squash₂ _ _) (λ { (y , n) →
        let z = y X.· X.inv x in
        Empty.rec (transport (R.quadratic z)
          T.∣ h , a , (λ e → n (sym (pres· (snd g) y (X.inv x) ∙ cong (fst g y V.·_)
            (presinv (snd g) x ∙ cong V.inv killed ∙ GroupTheory.inv1g (π'Gr 15 (S₊∙ 9))) ∙ V.·IdR _
            ) ∙ e)) ∣₁ (difference x y (q ∙ sym (odd y n)))) }) J.live)
        (parity (fst on-five x))
        where
        killed : isInKer g x
        killed = homPresℤ· (H h) x (pos 63)
          ∙ cong (pos 63 ℤ[ π'Gr 15 (S₊∙ 9) ]·_) p ∙ rUnitℤ· (π'Gr 15 (S₊∙ 9)) (pos 63)

private module RaiseMatrixEntries where
  -- The two paths on the five-sphere use a desuspension of the
  -- unique octonionic involution and the quaternionic projection.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StableStems.Range using (module Stem)
  open import StableStems.SeventhRange using () renaming (projection to σ)
  open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import BS3OctonionicProjection using (projection)
  open import LowProducts using (η; η²; ν)
  open import HigherStems.HopfPrimary using (σ₂; σ₂-class)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import ThreeByThree using (send; Period)
  import FifthInvolution as V
  import OctonionicInvolution as O
  open ST using (∣_∣₂)

  f₅ = η 2
  b₅ = η² 2 ∘∙ projection
  c₅ = ν 7

  open import Cubical.Algebra.Group.Base using (Group₀)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)

  module Unique (G : Group₀) (e : GroupEquiv (ℤGroup/ 240) G) where
    module A = GroupStr (snd G)
    module C = Chart 239 G e using (divide; generates; generator; period)
    t = pos 120 ℤ[ G ]· C.generator

    abstract
      two : Period 2 G t
      two = sym (multiply G C.generator 2 120) ∙ C.period _

      binary : (n : ℕ) → (pos n ℤ[ G ]· t ≡ A.1g) ⊎ (pos n ℤ[ G ]· t ≡ t)
      binary zero = inl refl
      binary (suc n) = Sum.rec (λ p → inr (cong (t A.·_) p ∙ A.·IdR _))
        (λ p → inl (cong (t A.·_) (p ∙ sym (A.·IdR t)) ∙ two)) (binary n)

      pole : (v : fst G) → Period 2 G v → ¬ (v ≡ A.1g) → v ≡ t
      pole v p nz = pick (pos n ℤ[ G ]· t) q (binary n)
        where
        pick : (a : fst G) → v ≡ a → (a ≡ A.1g) ⊎ (a ≡ t) → v ≡ t
        pick a e (inl z) = Empty.rec (nz (e ∙ z))
        pick a e (inr z) = e ∙ z
        y : fst G
        y = fst (C.divide 1 120 refl v p)
        n : ℕ
        n = fst (invEq (fst e) y)
        q : v ≡ pos n ℤ[ G ]· t
        q = sym (snd (C.divide 1 120 refl v p))
          ∙ cong (pos 120 ℤ[ G ]·_) (sym (C.generates y))
          ∙ sym (multiply G C.generator 120 n)
          ∙ cong (λ j → pos j ℤ[ G ]· C.generator) (Cubical.Data.Nat.·-comm 120 n)
          ∙ multiply G C.generator n 120

      normalize : (x : fst G) → x ≡ C.generator → pos 8 ℤ[ G ]· (pos 225 ℤ[ G ]· x) ≡ t
      normalize x p = sym (multiply G x 8 225)
        ∙ cong (pos 1800 ℤ[ G ]·_) p
        ∙ multiply G C.generator 15 120
        ∙ sym (A.·IdR _) ∙ snd (inverse 2 15 1 7 refl) G t two

  private
    G = Stem.G 7 0
    open Unique G (seventh-stem 0) using (t; pole; normalize)
    abstract
      high : ∣ σ₂ 0 ∘∙ degree 15 8 ∣₂ ≡ t
      high = source-degree 15 8 (σ₂ 0) ∙ cong (pos 8 ℤ[ G ]·_) (σ₂-class 0)
        ∙ normalize ∣ σ 0 ∣₂ (sym (seventh-stem-at-one 0))

  abstract
    raise-g : (v : V.Rep) → ∣ raise 11 4 4 (fst v) ∣₂ ≡ ∣ σ₂ 0 ∘∙ degree 15 8 ∣₂
    raise-g v = cong (fst (iterate 11 4 4)) (snd v)
      ∙ cong (fst (iterate 13 6 2)) V.marked
      ∙ pole _ (send {n = 2} (iterate 13 6 2) ∣ O.a ∣₂ O.twice) O.stable ∙ sym high

    raise-f : ∣ raise 5 4 4 f₅ ∣₂ ≡ ∣ η 6 ∣₂
    raise-f = refl

    raise-b : ∣ raise 14 5 4 b₅ ∣₂ ≡ ∣ η² 6 ∘∙ σ 3 ∣₂
    raise-b = Post.natural 14 7 5 (η² 2) 4 ∣ projection ∣₂

    raise-c : ∣ raise 14 11 4 c₅ ∣₂ ≡ ∣ ν 11 ∣₂
    raise-c = refl

private module SixteenNull where
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send)
  open import HigherStems.ExistingHopfOrders using (module Primary)
  open import HigherStems.HopfPrimary using (ν; σ; σ₂; σ₂-class)
  open import HigherStems.ScalarComposition using (source-degree)
  open import SixteenSlide using (a)
  open import SixteenParity using (module Symbol)
  import StemSeven.EtaPre as Pre
  open ST using (∣_∣₂)

  private
    K = π'Gr 18 (S₊∙ 9)
    pre = Pre.With.At.by (ν 10) (S₊∙ 9)
    post = π'∘∙Hom 18 (σ 0)

  abstract
    exists : T.∥ Symbol.RightNull ∥₁
    exists = Iso.fun ST.PathIdTrunc₀Iso
      (cong (fst pre) (source-degree 15 8 (σ₂ 0))
        ∙ homPresℤ· pre ∣ σ₂ 0 ∣₂ (pos 8)
        ∙ cong (pos 8 ℤ[ K ]·_) (cong (fst pre) (σ₂-class 0)
          ∙ homPresℤ· pre ∣ σ 0 ∣₂ (pos 225))
        ∙ sym (multiply K (fst post ∣ ν 11 ∣₂) 8 225)
        ∙ multiply K (fst post ∣ ν 11 ∣₂) 75 24
        ∙ cong (pos 75 ℤ[ K ]·_) (send {n = 24} post ∣ ν 11 ∣₂ (Primary.ν-period 11))
        ∙ rUnitℤ· K (pos 75))

private module TodaMatrixDifference where
  -- When the common composite is null the two ordinary brackets
  -- can be separated without introducing an independent third choice.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (ΣPathP; _×_)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (Susp; north; south; merid; toSusp)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω→)
  open import Cubical.Homotopy.Group.Base using (π'Gr; ∙Π)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import TodaMatrix using (module Pair)
  open import HigherStems.Toda using (module Bracket)

  private
    abstract
      cancel : {A : Type₀} {a b c d e : A}
        (p : a ≡ b) (t : b ≡ c) (q : c ≡ d) (r : c ≡ e) →
        (p ∙ t ∙ q) ∙ (sym q ∙ r) ≡ p ∙ (t ∙ r)
      cancel p t q r =
        sym (assoc p (t ∙ q) _) ∙ cong (p ∙_)
          (sym (assoc t q _) ∙ cong (t ∙_)
            (assoc q (sym q) r ∙ cong (_∙ r) (rCancel q) ∙ sym (lUnit r)))

  module Compare {m : ℕ} {A B C D : Pointed₀} (d : B →∙ A)
    (f : C →∙ B) (g : D →∙ B) (b : S₊∙ (suc m) →∙ C) (c : S₊∙ (suc m) →∙ D) where
    module M = Pair d f g b c
    module F = Bracket d f b
    module G = Bracket d g c using (RightNull; loop; representative; value)
    module H = GroupStr (snd (π'Gr (suc m) A))
    private
      X = S₊∙ (suc m)

    module At (p : M.Left) (q : M.Right) (t : M.Match) (r : G.RightNull) where
      private
        u = M.representative p q t
        v = G.representative q r
        w = F.representative p (t ∙ r)

        abstract
          concatenate : (x : typ X) → M.loop p q t x ∙ G.loop q r x ≡ F.loop p (t ∙ r) x
          concatenate x = cancel _ _ _ _ ∙ cong (sym (λ i → fst (p i) (fst b x)) ∙_)
            (assoc _ _ (snd d) ∙ cong (_∙ snd d)
              (sym (cong-∙ (fst d) (λ i → fst (t i) x) (λ i → fst (r i) x))
                ∙ cong (cong (fst d)) (sym (cong-∙ (λ a → fst a x) t r))))

          compare : M.loop p q t (pt X) ≡ refl → G.loop q r (pt X) ≡ refl →
            ∙Π u v ≡ w
          compare l k = ΣPathP (funExt eq , refl)
            where
            left : (x : typ X) → fst (Ω→ u) (toSusp X x) ≡ M.loop p q t x
            left x = sym (rUnit _)
              ∙ cong-∙ (fst u) (merid x) (sym (merid (pt X)))
              ∙ cong (M.loop p q t x ∙_) (cong sym l) ∙ sym (rUnit _)
            right : (x : typ X) → fst (Ω→ v) (toSusp X x) ≡ G.loop q r x
            right x = sym (rUnit _)
              ∙ cong-∙ (fst v) (merid x) (sym (merid (pt X)))
              ∙ cong (G.loop q r x ∙_) (cong sym k) ∙ sym (rUnit _)
            eq : (y : Susp (typ X)) → fst (∙Π u v) y ≡ fst w y
            eq north = refl
            eq south = refl
            eq (merid x i) j = (cong₂ _∙_ (left x) (right x) ∙ concatenate x) j i

      abstract
        difference : ((s : pt A ≡ pt A) → T.∥ s ≡ refl ∥₁) →
          M.value p q t H.· G.value (q , r) ≡ F.value (p , t ∙ r)
        difference simple = T.rec2 (ST.squash₂ _ _) (λ l k → cong ST.∣_∣₂ (compare l k))
          (simple _) (simple _)

open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ThreeByThree using (send; Period)
open import EleventhDescent using (A)
open import FiveFibre using (James; Agreement)
open import BinaryJamesFour using (H)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (η; η²; ν)
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (raise; iterate)
open RaiseMatrixEntries
open import SixteenSlide using (Y; a)
open import FifthInvolution using (Rep)

import TodaMatrix
import TodaMatrixRaise

import SixteenParity

private
  module Compare = TodaMatrixDifference.Compare (degree 8 2) (η 6) a (η² 6 ∘∙ σ 3) (ν 11)
    using (module At; module F; module G; module M)
  module J = GroupStr (snd Y)
  test = Torsion.scale Y (π'-comm 18 {A = S₊∙ 9}) 252
  up = iterate 15 4 4

  abstract
    connected : (p : pt (S₊∙ 9) ≡ pt (S₊∙ 9)) → T.∥ p ≡ refl ∥₁
    connected p = Tr.rec T.squash₁ T.∣_∣₁ (fst (isConnectedPath 1
      (isConnectedSubtr 2 7 (isConnectedPath 9 (sphereConnected 9) _ _)) p refl))

  module Law (W : Group₀) (φ : GroupHom W W) where
    module V = GroupStr (snd W)
    abstract
      odd : (z y x : fst W) → z V.· y ≡ x →
        isInKer φ z → ¬ isInKer φ y → ¬ isInKer φ x
      odd z y x path even live killed = live (sym (V.·IdL _)
        ∙ cong (V._· fst φ y) (sym even)
        ∙ sym (IsGroupHom.pres· (snd φ) z y)
        ∙ cong (fst φ) path ∙ killed)

Result = T.∥ Σ[ x ∈ fst Y ] Compare.F.Member x × (¬ Period 252 Y x) ∥₁

private
  abstract
    extract : (p : Compare.M.Left) (q : Compare.M.Right) (t : Compare.M.Match) →
      Period 252 Y (Compare.M.value p q t) → Compare.G.RightNull → Result
    extract p q t even r =
      T.∣ Compare.F.value (p , t ∙ r) , T.∣ (p , t ∙ r) , refl ∣₁ ,
        Law.odd Y test (Compare.M.value p q t) (Compare.G.value (q , r))
          (Compare.F.value (p , t ∙ r)) (Compare.At.difference p q t r connected)
          even (SixteenParity.detects (Compare.G.value (q , r)) T.∣ (q , r) , refl ∣₁) ∣₁

    split : (z : fst Y) → Compare.M.Member z → Period 252 Y z → Result
    split z m even = T.rec2 T.squash₁ (λ { (p , q , t , e) →
      extract p q t (subst (Period 252 Y) (sym e) even) }) m SixteenNull.exists

module On (v : Rep) where
  module M = TodaMatrix.Pair (degree 4 2) f₅ (fst v) b₅ c₅
  private
    module Step = TodaMatrixRaise.Four 2 f₅ (fst v) b₅ c₅ using (four)
    module Fix = TodaMatrixRaise.Change (degree 8 2)
      (raise 5 4 4 f₅) (raise 11 4 4 (fst v)) (raise 14 5 4 b₅) (raise 14 11 4 c₅) using (send)

  abstract
    from-member : (x : fst A) → M.Member x →
      (h : James) → Agreement h → isInKer (H h) x → Result
    from-member x m h agree zero = split (fst up x)
      (Fix.send (degree 8 2) (η 6) a (η² 6 ∘∙ σ 3) (ν 11)
        refl raise-f (raise-g v) raise-b raise-c _ (Step.four x m))
      (send {n = 252} up x (FifthMatrixParity.At.period h agree x zero))

    parity : (p : M.Left) → (q : M.Right) → (t : M.Match) →
      (h : James) → Agreement h → isInKer (H h) (M.value p q t) → Result
    parity p q t = from-member _ (M.from-choices p q t)
