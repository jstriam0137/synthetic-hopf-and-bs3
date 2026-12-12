{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FifthStem where

private
  module NineRunDescent where
    -- Remove four units of degree without changing a second readout.
    -- If degree two is excluded, no residue 1, 2 or 3 can occur.
    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; suc)
    open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; abs→⊎)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.Data.Sigma using (_×_)
    import Cubical.Data.Empty as ⊥
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·-negsuc)

    module On (A B C : Group₀) (p : GroupHom A B) (g : GroupHom A C)
      (u : fst B) (no-two : (x : fst A) → ¬ (fst p x ≡ pos 2 ℤ[ B ]· u)) where
      private
        module H = GroupStr (snd A)
        module J = GroupStr (snd B)
        module K = GroupStr (snd C)
        open IsGroupHom
        d : ℕ → fst B
        d n = pos n ℤ[ B ]· u

        one : (x : fst A) → ¬ (fst p x ≡ d 1)
        one x h = no-two (x H.· x) (pres· (snd p) x x ∙ cong₂ J._·_ (h ∙ J.·IdR u) h)

        plus-four : (n : ℕ) → d (4 Cubical.Data.Nat.+ n) ≡ d 4 J.· d n
        plus-four n = J.·Assoc u u (u J.· (u J.· d n))
          ∙ J.·Assoc (u J.· u) u (u J.· d n)
          ∙ J.·Assoc ((u J.· u) J.· u) u (d n)
          ∙ cong (J._· d n) (sym (J.·Assoc (u J.· u) u u)
            ∙ sym (J.·Assoc u u (u J.· u))
            ∙ cong (λ z → u J.· (u J.· (u J.· z))) (sym (J.·IdR _)))

        invert : (x : fst A) → fst p x ≡ J.inv (d 4) → fst p (H.inv x) ≡ d 4
        invert x h = presinv (snd p) x ∙ cong J.inv h ∙ GroupTheory.invInv B _

        flip-null : (x : fst A) → isInKer g x → isInKer g (H.inv x)
        flip-null x h = presinv (snd g) x ∙ cong K.inv h ∙ GroupTheory.inv1g C

      Adjust : fst A → Type₀
      Adjust x = Σ[ y ∈ fst A ] isInKer p y × (fst g y ≡ fst g x)

      private
        module With (a : fst A) (four : fst p a ≡ d 4) (zero : isInKer g a) where
          three : (x : fst A) → ¬ (fst p x ≡ d 3)
          three x h = one (a H.· H.inv x)
            (pres· (snd p) a _ ∙ cong₂ J._·_ four (presinv (snd p) x ∙ cong J.inv h)
              ∙ sym (J.·Assoc u (d 3) (J.inv (d 3))) ∙ cong (u J.·_) (J.·InvR _))

          shift : (x : fst A) → fst g (H.inv a H.· x) ≡ fst g x
          shift x = pres· (snd g) _ _ ∙ cong (K._· fst g x) (flip-null a zero) ∙ K.·IdL _

          down : (n : ℕ) (x : fst A) → fst p x ≡ d (4 Cubical.Data.Nat.+ n) →
            fst p (H.inv a H.· x) ≡ d n
          down n x h = pres· (snd p) _ _
            ∙ cong₂ J._·_ (presinv (snd p) a ∙ cong J.inv four) (h ∙ plus-four n)
            ∙ J.·Assoc (J.inv (d 4)) (d 4) (d n) ∙ cong (J._· d n) (J.·InvL _) ∙ J.·IdL _

          positive : (n : ℕ) (x : fst A) → fst p x ≡ d n → Adjust x
          positive 0 x h = x , h , refl
          positive 1 x h = ⊥.rec (one x h)
          positive 2 x h = ⊥.rec (no-two x h)
          positive 3 x h = ⊥.rec (three x h)
          positive (suc (suc (suc (suc n)))) x h =
            let y , r , s = positive n (H.inv a H.· x) (down n x h)
            in y , r , s ∙ shift x

          all : (x : fst A) (z : ℤ) → fst p x ≡ z ℤ[ B ]· u → Adjust x
          all x (pos n) h = positive n x h
          all x (negsuc n) h =
            let y , r , s = positive (suc n) (H.inv x)
                  (presinv (snd p) x ∙ cong J.inv (h ∙ ℤ·-negsuc B n u) ∙ GroupTheory.invInv B _)
            in H.inv y , (presinv (snd p) y ∙ cong J.inv r ∙ GroupTheory.inv1g B) ,
              presinv (snd g) y ∙ cong K.inv (s ∙ presinv (snd g) x) ∙ GroupTheory.invInv C _

      abstract
        adjust : (a : fst A) (z : ℤ) → abs z ≡ 4 → fst p a ≡ z ℤ[ B ]· u → isInKer g a →
          (x : fst A) (m : ℤ) → fst p x ≡ m ℤ[ B ]· u → Adjust x
        adjust a z eq h k with abs→⊎ z 4 eq
        ... | inl q = With.all a (h ∙ cong (_ℤ[ B ]· u) q) k
        ... | inr q = With.all (H.inv a) (invert a (h ∙ cong (_ℤ[ B ]· u) q ∙ ℤ·-negsuc B 3 u))
          (flip-null a k)

private
  module NineRunSeven where
    -- Once degree two is excluded, subtract an integral multiple of
    -- the eighth attaching class. Its loop readout vanishes since it
    -- bounds in X₈. A sphere with zero projection then lifts through X₆.
    open import Cubical.Foundations.Prelude hiding (lower)
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Function using (_∘_)
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Sigma using (ΣPathP)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
    open import Cubical.HITs.Susp using (merid)
    import Cubical.HITs.Pushout as P
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
    open import Cubical.Algebra.Group.Morphisms using (isInKer)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.EnhancedChain using (Enhanced)
    open import StemSeven.PairCollapse using (inc; collapse; module Under)
    open import StemSeven.DegreeTwoCell using (Twice)
    open import StemSeven.ProjectiveExtension using (L)
    import StemSeven.MiddleDegree as Order
    import StemSeven.NineRunLift as Cell

    open import StemSeven.NineRunExcision using (Through; module BM)

    module On (e : Enhanced) where
      open Enhanced e
      open Cell.On e using (X₆; X₇; c₆; c₇; r₇; g)
      i = inc a₆
      NoTwo = (y : S₊ 7 → X₇) → ¬ Twice (collapse ∘ y)
      Low : (S₊ 7 → X₇) → Type₀
      Low y = T.∥ Σ[ z ∈ (S₊ 7 → X₆) ] (r₇ ∘ i) ∘ z ≡ r₇ ∘ y ∥₁

      private
        module O = Order.On t r₆ e₆ r₈ e₈
        module M = BM 3 6 7 i c₆ (inrConnected 7 (λ _ → tt) a₆
          (isConnected→isConnectedFun 7 (sphereConnected 6))) (1 , refl)
        b = a₇ (ptSn 7)
        A : Pointed₀
        A = X₇ , b
        B = S₊∙ 7
        C : Pointed₀
        C = L , r₇ b
        u : π' 7 B
        u = ST.∣ idfun∙ B ∣₂
        a : B →∙ A
        a = a₇ , refl
        r' : A →∙ C
        r' = r₇ , refl
        h = π'∘∙Hom 6 r'

        abstract
          disk : isInKer h ST.∣ a ∣₂
          disk = cong ST.∣_∣₂ (constantPointed≡ (r' ∘∙ a) (funExt λ x →
            cong (fst ∘ g) (sym (P.push x) ∙ P.push (ptSn 7))))

        module Pointed (no : NoTwo) (p : collapse b ≡ ptSn 7) where
          c : A →∙ B
          c = collapse , p
          q = π'∘∙Hom 6 c
          abstract
            excluded : (x : π' 7 A) → ¬ (fst q x ≡ pos 2 ℤ[ π'Gr 6 B ]· u)
            excluded = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → isProp⊥ _ _))
              λ y v → no (fst y) (snd (c ∘∙ y) , v)
          module R = NineRunDescent.On (π'Gr 6 A) (π'Gr 6 B) (π'Gr 6 C) q h u excluded

          abstract
            lift-zero : (y : B →∙ A) → isInKer q ST.∣ y ∣₂ → Through 7 i (fst y)
            lift-zero y v = M.factor (Under.sphere a₆) (fst y) (T.map
              (λ z → funExt (λ x → Under.law a₆ (fst y x)) ∙ cong fst z
                ∙ funExt (λ _ → merid (ptSn 6)))
              (Iso.fun (ST.PathIdTrunc₀Iso {a = c ∘∙ y} {b = const∙ _ _}) v))

            through : (y : B →∙ A) → (x : π' 7 A) → isInKer q x →
              fst h x ≡ fst h ST.∣ y ∣₂ → Low (fst y)
            through y = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → funExt λ _ → T.squash₁ _ _))
              λ w v s → T.map2 (λ { (z , t) eq → z , cong (r₇ ∘_) t ∙ cong fst eq })
                (lift-zero w v)
                (Iso.fun (ST.PathIdTrunc₀Iso {a = r' ∘∙ w} {b = r' ∘∙ y}) s)

            reduce : Order.Degree 6 (O.v , p) 4 → (y : B →∙ A) → Low (fst y)
            reduce (d , l , t) y =
              let z , s = πₙ'Sⁿ-gen-by-idfun 6 (fst q ST.∣ y ∣₂)
                  eq : c ∘∙ a ≡ (O.v , p)
                  eq = ΣPathP (refl , sym (lUnit p))
                  w , v , k = R.adjust ST.∣ a ∣₂ d l (cong ST.∣_∣₂ eq ∙ t) disk ST.∣ y ∣₂ z s
              in through y w v k

      abstract
        lower : NoTwo → (y : S₊ 7 → X₇) → Low y
        lower no y = Tr.rec T.squash₁ (λ z →
          T.rec T.squash₁ (λ { (p , d) → Pointed.reduce no p d (y , z) }) O.degree₄)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 2 c₇) (y (ptSn 7)) b))

    abstract
      lower : (e : Enhanced) → On.NoTwo e → (y : S₊ 7 → Cell.On.X₇ e) → On.Low e y
      lower = On.lower

-- The lift from the seventh to the sixth skeleton is the step at
-- which a degree-two map could have obstructed the argument.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.LowerStableStems using (Fifth)
import StemSeven.FourthStem as F
import StemSeven.TwoRims as Tests
import StemSeven.TwoLowerStems as TLS
import StemSeven.EnhancedChain as C
import StemSeven.EightRunResult as Result

import StemSeven.ExcludeTwo as X
import StemSeven.NineRunShort as N
import StemSeven.ThirdPrimary as Part
import StemSeven.NoOneSix as Six
import StemSeven.WeakSix as W

abstract
  eight : TLS.Eight
  eight x = T.rec T.squash₁ (λ e →
    Result.finish F.q F.chart F.eta-onto Part.a Part.covers Tests.eta-cube
      e (NineRunSeven.lower e (X.exclude e)) x) C.stages

  fifth-stem : Fifth
  fifth-stem = TLS.On.fifth F.q F.chart F.fourth-stem eight Tests.four (snd Six.six)

  lower-nine : W.Nine
  lower-nine = N.nine Part.covers F.fourth-stem fifth-stem

  postcompose : W.Last
  postcompose = W.On.result F.q F.chart F.fourth-stem lower-nine Tests.four Tests.five Six.six
