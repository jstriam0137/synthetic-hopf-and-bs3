{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreJamesHalf where

-- A Moore extension of η₃ determines a family of halves.
-- H on the extension reads the top cell. To identify its double,
-- test it on a coextension of η₃, whose Hopf image is η₅.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import SuspendedCofiber using (module Exactness)
open import SuspendedEtaChain using (η₃; η₄; η₅; η₅-nonzero)
open import BinaryMooreTop using (module At)
import MooreCoextensionSuspension as Lift
import LoopHopf
import LoopSquare
import Puppe
open S using (∣_∣₂)
open IsGroupHom

module T₀ = At 1
module M = T₀.M
module L = LoopHopf.Between (S₊∙ 2) (S₊∙ 4)
module A = L.Source
private module B = L.Target
module Test = Lift.At 3 2 2 η₃
module Q = LoopSquare.On (S₊∙ 3) using (doubles; square)
V = Ω (S₊∙ 3)
W = π'Gr 3 V
R = π'Gr 4 (S₊∙ 3)
D = π'Gr 5 (S₊∙ 3)
η² = η₃ ∘∙ η₄
Choices = (v : fst R) → (v ≡ 1π' 5) ⊎ (v ≡ ∣ η² ∣₂)
NullTest : L.James → Type₀
NullTest h = (x : fst D) → pos 2 ℤ[ D ]· x ≡ 1π' 6 → isInKer (L.H h 4) x

module For (h : L.James) (f : M.M →∙ V)
  (first : pos 2 ℤ[ π'Gr 2 V ]· ∣ f ∘∙ M.bottom ∣₂ ≡ 1π' 3)
  (read : ∣ h ∘∙ f ∣₂ ≡ T₀.axis) where
  module Evaluation (n : ℕ) (g : S₊∙ (suc n) →∙ S₊∙ 3)
    (v : S₊∙ (suc (suc n)) →∙ M.M) (top : M.top ∘∙ v ≡ suspMap n g) where
    k = suc n
    G = π'Gr (suc k) (S₊∙ 3)
    y = fst (A.up k) ∣ f ∘∙ v ∣₂
    abstract
      hopf : fst (L.H h k) y ≡ ∣ suspMap k (suspMap n g) ∣₂
      hopf = cong (fst (B.up k))
        (cong (fst (π'∘∙Hom k h)) (Iso.ret (fst (A.adj k)) ∣ f ∘∙ v ∣₂)
          ∙ cong ∣_∣₂ (sym (∘∙-assoc h f v)))
        ∙ T₀.evaluate k (h ∘∙ f) read v _ top

      double : pos 2 ℤ[ G ]· y ≡ fst (A.up k) ∣ (Q.square ∘∙ f) ∘∙ v ∣₂
      double = sym (homPresℤ· (A.up k) ∣ f ∘∙ v ∣₂ (pos 2))
        ∙ cong (fst (A.up k)) (sym (Q.doubles k ∣ f ∘∙ v ∣₂)
          ∙ cong ∣_∣₂ (sym (∘∙-assoc Q.square f v)))

  private
    module Pull = Puppe.Spheres (S₊∙ 2) using (natural)
    off : ∣ (Q.square ∘∙ f) ∘∙ M.bottom ∣₂ ≡ 1π' 3
    off = cong ∣_∣₂ (∘∙-assoc Q.square f M.bottom) ∙ Q.doubles 2 ∣ f ∘∙ M.bottom ∣₂ ∙ first

  module AtTop (t : S₊∙ 4 →∙ V) (p : ∣ t ∘∙ M.top ∣₂ ≡ ∣ Q.square ∘∙ f ∣₂) where
    z = fst (A.up 3) ∣ t ∣₂
    module On (n : ℕ) (g : S₊∙ (suc n) →∙ S₊∙ 3)
      (v : S₊∙ (suc (suc n)) →∙ M.M) (top : M.top ∘∙ v ≡ suspMap n g) where
      open Evaluation n g v top
      import StemSeven.EtaPre as Pre
      u = suspMap n g
      pre = Pre.With.At.by u (S₊∙ 3)

      private
        abstract
          natural : (w : fst R) →
            S.map (_∘∙ u) (fst (A.down 3) w) ≡ fst (A.down k) (fst pre w)
          natural = S.elim (λ _ → S.isSetPathImplicit) λ a → Pull.natural k 3 u a
            ∙ cong (fst (A.down k)) (cong ∣_∣₂ (cong (a ∘∙_) (Pre.With.to-normal u)))

      abstract
        value : pos 2 ℤ[ G ]· y ≡ fst pre z
        value = double ∙ cong (fst (A.up k))
          (cong (S.map (_∘∙ v)) (sym p) ∙ cong ∣_∣₂ (∘∙-assoc t M.top v ∙ cong (t ∘∙_) top)
            ∙ cong (S.map (_∘∙ u)) (sym (Iso.ret (fst (A.adj 3)) ∣ t ∣₂)) ∙ natural z)
          ∙ Iso.sec (fst (A.adj k)) _

    abstract
      nonzero : NullTest h → T.∥ Test.Lift ∥₁ → ¬ (z ≡ 1π' 5)
      nonzero killed v q = η₅-nonzero (T.rec (S.squash₂ _ _) (λ { (v , top) → leg v top }) v)
        where
        leg : (v : S₊∙ 5 →∙ M.M) → M.top ∘∙ v ≡ η₄ → ∣ η₅ ∣₂ ≡ 1π' 6
        leg v top = sym E.hopf ∙ killed E.y (D.value ∙ cong (fst D.pre) q ∙ pres1 (snd D.pre))
          where
          module E = Evaluation 3 η₃ v top
          module D = On 3 η₃ v top

  module Result (s : Choices) (kill : NullTest h) (e : T.∥ Test.Lift ∥₁)
    (n : ℕ) (g : S₊∙ (suc n) →∙ S₊∙ 3)
    (v : S₊∙ (suc (suc n)) →∙ M.M) (top : M.top ∘∙ v ≡ suspMap n g) where
    open Evaluation n g v top public
    abstract
      twice : pos 2 ℤ[ G ]· y ≡ ∣ η² ∘∙ suspMap k (suspMap n g) ∣₂
      twice = T.rec (S.squash₂ _ _) (λ { (t , p) → from t p })
        (Exactness.Factor.through-top M.degree (Q.square ∘∙ f) off)
        where
        from : (t : S₊∙ 4 →∙ V) → ∣ t ∘∙ M.top ∣₂ ≡ ∣ Q.square ∘∙ f ∣₂ →
          pos 2 ℤ[ G ]· y ≡ ∣ η² ∘∙ suspMap k (suspMap n g) ∣₂
        from t p = F.value ∙ cong (fst F.pre)
          (Sum.rec (λ r → Empty.rec (Top.nonzero kill e r)) (λ r → r) (s Top.z))
          where
          module Top = AtTop t p
          module F = Top.On n g v top
